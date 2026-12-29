/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadSymFam
import ArchytasZX.FamCellsIndex

/-!
# Texts whose phases read the copy index

A `repeat` line may name an index, `repeat n as B index j: …`, that the phases of the box read. The text
at copy `c` is the text without the words `index j`, read with `j` at `c` (`ReadBy`). The diagram at a
count is `famExpand` of the text's family diagram, the phase of copy `c` of a node being that of the text
at copy `c` (`flatBy`, `envBy`). `SameBy` is `SameAt` for such texts, and `sideBy_ok` proves a side of it
from a family diagram over `joinEnv`.
-/

namespace ArchytasZX.Read

open Diagram DBridge

/-! ## Reading -/

/-- The words of a line up to its colon. -/
def upto (l : List Tok) : List Tok := l.takeWhile (· ≠ .p 58)

/-- The index that a `repeat` line names. -/
def indexOf : List Tok → Option ℕ
  | .w c _ _ :: r =>
    if Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) then
      match (upto r).dropWhile (!isWord? (code ['i', 'n', 'd', 'e', 'x']) ·) with
      | [_, .w j _ _] => some j
      | _ => none
    else none
  | _ => none

/-- A line without the index that it names. -/
def unindexed (l : List Tok) : List Tok :=
  if (indexOf l).isSome then (upto l).dropLast.dropLast ++ l.drop (upto l).length else l

/-- The nodes that a line declares or repeats, each with the names in its brackets. -/
def reads : List Tok → List (ℕ × List (ℕ × ℕ))
  | .w g _ _ :: .p 61 :: r => [(g, uses false 0 0 r)]
  | l => (body l).zipIdx.map fun q => match q.1 with
    | .w g _ _ :: .p 61 :: r => (g, uses false 0 0 r)
    | .w c s n :: .p 40 :: r => (256 * (q.2 + 1), uses false 0 0 (.w c s n :: .p 40 :: r))
    | .w c _ _ :: _ => (c, [])
    | _ => (0, [])

/-- The nodes whose phases read an index. -/
def readers (ls : List (List Tok)) : List ℕ :=
  let J := ls.filterMap indexOf
  ((ls.flatMap reads).filter fun q => q.2.any fun u => J.any (Nat.beq u.2)).map (·.1)

/-- An index is read only between the braces of a node that its box repeats. -/
def inScope (ls : List (List Tok)) : Bool :=
  let J := ls.filterMap indexOf
  (ls.flatMap reads).all (fun q => q.2.all fun u => !J.any (Nat.beq u.2) || (Nat.beq u.1 0 &&
    ls.any fun l => decide (indexOf l = some u.2) && (reads l).any fun p => Nat.beq p.1 q.1)) &&
  ls.all fun l => (names l).all (fun u => !J.any (Nat.beq u.2) || Nat.beq u.1 0) && match l with
    | .w _ _ _ :: .p 61 :: _ => true
    | .w c _ _ :: _ => Nat.beq c (code ['r', 'e', 'p', 'e', 'a', 't']) || l.all fun t => !J.any (isWord? · t)
    | _ => true

/-- `S c` is the text `t` at copy `c`, each index that it names read as `c`, and `R` are the nodes whose
phases read one. -/
def ReadBy (vs : List (String × ℕ)) (t : String) (S : ℕ → Src) (R : List ℕ) : Prop :=
  let ls := lines (lex t.toList 0 0 0)
  (gaps t.toList 0).isSome = true ∧ inScope ls = true ∧ R = readers ls ∧ ∃ (js : List String) (t' : String),
    js.map (fun j => code j.toList) = (ls.filterMap indexOf).dedup ∧
    lines (lex t'.toList 0 0 0) = ls.map unindexed ∧ ∀ c, readAt (vs ++ js.map (·, c)) t' = some (S c)

/-! ## Meaning -/

/-- The phase index `4 pair(g, c) + 3` is node `g`'s phases at copy `c`; the others are as at copy 0. -/
noncomputable def envBy (S : ℕ → Src) : Env :=
  { (S 0).env with phase := fun i =>
      if i % 4 = 3 then (S (i / 4).unpair.2).env.phase (4 * (i / 4).unpair.1) else (S 0).env.phase i }

/-- Whether `n` is a spider named in `R`. -/
def reader (R : List ℕ) (n : DNode) : Bool :=
  decide (n.kind = .Z ∨ n.kind = .X) && R.any fun g => Nat.beq (4 * g) n.ph

/-- The phase indices of the nodes named in `R` at each copy. -/
def byCopy (R : List ℕ) (ns : List DNode) : List (ℕ × Ix) :=
  (ns.filter (reader R)).map fun n => (n.id, fun _ c => 4 * Nat.pair (n.ph / 4) c + 3)

/-- Every node named in `R` is a Z or an X spider. -/
def spiders (R : List ℕ) (ns : List DNode) : Bool := R.all fun g => ns.any (reader [g])

/-- The diagram without boxes, for boxes of one count, no ring, and an index read by spiders only. -/
def flatBy (S : ℕ → Src) (R : List ℕ) : Option Diagram :=
  match (S 0).boxes with
  | b :: bs => if (bs.all fun c => Nat.beq c.mult b.mult) = true ∧ (S 0).loops = [] ∧
      spiders R (S 0).nodes = true then
      let F := (S 0).srt.famOf ((S 0).links.map (·.2))
      some ((({ F.1 with ph := byCopy R (S 0).nodes } : FamDiagram).famExpand b.mult).thinAll F.2)
      else none
  | [] => none

/-- What a text means: the diagram and its environment. -/
def MeansBy (S : ℕ → Src) (R : List ℕ) (E : Env) (x : Diagram) : Prop :=
  if R = [] then E = (S 0).env ∧ (S 0).flat = some x else E = envBy S ∧ flatBy S R = some x

/-- `SameAt` for texts without discards whose phases may read the copy index. -/
def SameBy (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧
  ∃ (a b : ℕ → Src) (ra rb : List ℕ), ReadBy vs L a ra ∧ ReadBy vs R b rb ∧ (a 0).Once ∧ (b 0).Once ∧
    (a 0).good ∧ (b 0).good ∧ (a 0).mixed = false ∧ (b 0).mixed = false ∧
    ∃ (A B : Env) (x y : Diagram), MeansBy a ra A x ∧ MeansBy b rb B y ∧ Placed x ∧ Placed y ∧
      x.outs.length = y.outs.length ∧ x.bdims.map A.dimv = y.bdims.map B.dimv ∧
      ∀ σ, x.InRange A σ → (a 0).tot * x.eval A σ = (b 0).tot * y.eval B σ

/-- The text `t` is read at `vs` as `D` over `E` with the scalar `s` and `o` outputs. -/
def SideBy (vs : List (String × ℕ)) (o : ℕ) (t : String) (E : Env) (s : ℂ) (D : Diagram) : Prop :=
  ∃ (S : ℕ → Src) (R : List ℕ) (A : Env) (x : Diagram), ReadBy vs t S R ∧ (S 0).Once ∧ (S 0).good ∧
    (S 0).mixed = false ∧ MeansBy S R A x ∧ Placed x ∧ x.outs.length = o ∧
    x.bdims.map A.dimv = D.bdims.map E.dimv ∧ (S 0).tot = s ∧
    ∀ σ, D.InRange E σ → x.eval A σ = D.eval E σ

theorem sameBy_of {vs : List (String × ℕ)} {L R : String} {o : ℕ} {E : Env}
    {s s' t t' c : ℂ} {D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (h : DEqual E s D s' D') (a : SideBy vs o L E t D) (b : SideBy vs o R E t' D')
    (h1 : t = c * s) (h2 : t' = c * s') : SameBy vs L R := by
  obtain ⟨S, ra, A, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨S', rb, B, y, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b
  refine ⟨uses_of hn hu, S, S', ra, rb, a1, b1, a2, b2, a3, b3, a4, b4, A, B, x, y, a5, b5, a6, b6,
    a7.trans b7.symm, by rw [a8, b8, h.1], fun σ hσ => ?_⟩
  have hD := (inRange_iff a8 σ).1 hσ
  have hD' : D'.InRange E σ := by
    have hl := congrArg List.length h.1
    simp only [Diagram.bdims, List.length_map] at hl
    unfold Diagram.InRange at hD ⊢
    rw [← h.1, ← hl]; exact hD
  rw [a9, b9, a10 σ hD, b10 σ hD', h1, h2, mul_assoc, mul_assoc, h.2 σ hD]

theorem unindexed_id {l : List Tok} (h : indexOf l = none) : unindexed l = l := by
  unfold unindexed; rw [h]; rfl

/-- A text that names no index. -/
theorem sideBy_plain {vs : List (String × ℕ)} {o : ℕ} {t : String} {l : List Char} {E : Env} {s : ℂ}
    {D : Diagram} (ht : t = String.ofList l) (hg : (gaps l 0).isSome = true)
    (hc : ((lines (lex l 0 0 0)).filterMap indexOf = [] ∧ inScope (lines (lex l 0 0 0)) = true ∧
      readers (lines (lex l 0 0 0)) = []))
    (h : SideAt vs false false o t E s D) : SideBy vs o t E s D := by
  obtain ⟨S, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨h1, h2, h3⟩ := hc
  have e : t.toList = l := by rw [ht, String.toList_ofList]
  refine ⟨fun _ => S, [], S.env, x, ?_, a2, a3, a4, ?_, a6, a7, a8, a9, a10⟩
  · refine ⟨by rw [e]; exact hg, by rw [e]; exact h2, by rw [e, h3], [], t, ?_, ?_, fun c => ?_⟩
    · rw [e, h1]; rfl
    · rw [e]
      exact ((List.map_congr_left (g := id) fun a ha =>
        unindexed_id (List.filterMap_eq_nil_iff.1 h1 a ha)).trans (List.map_id _)).symm
    · simpa using a1
  · unfold MeansBy
    rw [if_pos rfl]
    exact ⟨rfl, a5⟩

/-! ## The expansion with phases by copy -/

/-- Every node of `Y` has the kind and the dimension of one of `X`. -/
def NodesOf (X Y : Diagram) : Prop := ∀ y ∈ Y.nodes, ∃ x ∈ X.nodes, x.kind = y.kind ∧ x.dim = y.dim

theorem NodesOf.trans {X Y W : Diagram} (h : NodesOf X Y) (h' : NodesOf Y W) : NodesOf X W :=
  fun w hw => by
    obtain ⟨y, hy, e1, e2⟩ := h' w hw
    obtain ⟨x, hx, f1, f2⟩ := h y hy
    exact ⟨x, hx, f1.trans e1, f2.trans e2⟩

theorem nodes_gather (D : Diagram) (b : DBox) : (D.gather b).nodes = D.nodes := by
  unfold Diagram.gather
  generalize D.boxes.length = f, b.parent = a
  induction f generalizing D a with
  | zero => rfl
  | succ f ih =>
    unfold Diagram.gather.go
    cases a.bind fun a => D.boxes.find? (·.id = a) with
    | none => rfl
    | some o =>
      simp only
      split_ifs
      · exact ih D _
      · exact ih _ _

theorem nodesOf_copy (D : Diagram) (b : DBox) (k : ℕ) : NodesOf D (D.copyNodes b k) := by
  intro y hy
  simp only [Diagram.copyNodes, List.mem_flatMap] at hy
  obtain ⟨x, hx, hy⟩ := hy
  refine ⟨x, hx, ?_⟩
  split_ifs at hy
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨rfl, rfl⟩
  · rw [List.mem_singleton] at hy
    subst hy
    exact ⟨rfl, rfl⟩

theorem nodesOf_grow (D : Diagram) (b : DBox) (k : ℕ) : NodesOf D (D.growPorts b k) := by
  intro y hy
  simp only [Diagram.growPorts, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl, rfl⟩

theorem nodesOf_step (D : Diagram) (ks : ℕ → ℕ) (b : DBox) : NodesOf D (D.step ks b) := by
  have hg : NodesOf D (D.gather b) := fun y hy => ⟨y, by rwa [nodes_gather] at hy, rfl, rfl⟩
  unfold Diagram.step Diagram.expandNode Diagram.expandPort
  split_ifs
  exacts [hg.trans (nodesOf_copy _ b _), nodesOf_copy _ b _, hg.trans (nodesOf_grow _ b _),
    nodesOf_grow _ b _]

theorem nodesOf_fuel (ks : ℕ → ℕ) : ∀ (f : ℕ) (D : Diagram), NodesOf D (expandFuel ks f D)
  | 0, D => fun y hy => ⟨y, hy, rfl, rfl⟩
  | f + 1, D => by
    rw [expandFuel_succ]
    cases D.pick with
    | none => exact fun y hy => ⟨y, hy, rfl, rfl⟩
    | some b => exact (nodesOf_step D ks b).trans (nodesOf_fuel ks f _)

theorem nodesOf_expand (D : Diagram) (ks : ℕ → ℕ) : NodesOf D (D.expandK ks) :=
  nodesOf_fuel ks _ D

section

variable {E' E : Env} {X D : FamDiagram} {n : ℕ}

/-- Only links and phases by copy besides the template. -/
def _root_.ArchytasZX.FamDiagram.PhOnly (F : FamDiagram) : Prop :=
  F.pairs = [] ∧ F.dim = [] ∧ F.legs = []

theorem node_ph {F : FamDiagram} (h : F.PhOnly) (n : ℕ) (y : DNode) : F.node n y =
    { y with ph := FamDiagram.ixAt n F.ph (F.orgOf n y.id).1 (F.orgOf n y.id).2 y.ph } := by
  obtain ⟨hp, hd, hl⟩ := h
  have hs : ∀ x j out (ds : List ℕ), F.side n x j out ds = ds := fun x j out ds => by
    simp only [FamDiagram.side, FamDiagram.cnt_plain n hp, FamDiagram.growC_one, hl, FamDiagram.ixAt,
      List.lookup_nil, FamDiagram.map_getD]
  simp only [FamDiagram.node, hs, hd]
  rfl

theorem famExpand_ph (h : D.PhOnly) (n : ℕ) : D.famExpand n =
    { D.X n with nodes := (D.X n).nodes.map (D.node n),
                 wires := (D.X n).wires ++ D.links.flatMap (D.linkWires n) } := by
  have hm : D.mv n = id := funext (FamDiagram.mv_plain n h.1)
  simp only [FamDiagram.famExpand, h.1, List.zipIdx_nil, List.flatMap_nil, List.append_nil, hm, id,
    List.map_id]
  simp only [Prod.mk.eta, List.map_id']

theorem org_find (F : FamDiagram) (n y : ℕ) : F.orgOf n y =
    ((((F.X n).nodes.map (·.id)).zip (F.org n)).find? (·.1 = y) |>.map (·.2)).getD (y, 0) := by
  unfold FamDiagram.orgOf
  rw [List.zip_map_left, List.find?_map, Option.map_map]
  rfl

/-- Two lists of phase indices, equal phases at every copy below the first dimension. -/
def PhLike (E' E : Env) (n : ℕ) : List (ℕ × Ix) → List (ℕ × Ix) → Prop :=
  List.Forall₂ fun p q => p.1 = q.1 ∧ ∀ c, ∀ k < E.dimv 0, ex (E'.phase (p.2 n c) k) = ex (E.phase (q.2 n c) k)

theorem PhLike.at_ {P Q : List (ℕ × Ix)} (h : PhLike E' E n P Q) (x c : ℕ) :
    (P.lookup x = none ∧ Q.lookup x = none) ∨ ∃ f g, P.lookup x = some f ∧ Q.lookup x = some g ∧
      ∀ k < E.dimv 0, ex (E'.phase (f n c) k) = ex (E.phase (g n c) k) := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons p q P Q h _ ih =>
    obtain ⟨a, f⟩ := p
    obtain ⟨b, g⟩ := q
    obtain ⟨rfl, h⟩ := h
    simp only [List.lookup_cons]
    cases x == a with
    | true => exact .inr ⟨f, g, rfl, rfl, h c⟩
    | false => exact ih

theorem SimB.famPh (S : SimB E' E X.base D.base) (hX : X.PhOnly) (hD : D.PhOnly)
    (hl : X.links = D.links) (n : ℕ) (hp : PhLike E' E n X.ph D.ph)
    (hk : ∀ m ∈ D.base.nodes, m.dim = 0 ∧ m.kind ∈ ([.Z, .X, .F, .T, .Ti, .W] : List Kind)) :
    Sim E' E (X.famExpand n) (D.famExpand n) := by
  have T : SimB E' E (X.X n) (D.X n) := S.expandK _
  have ho : X.org n = D.org n := by rw [org_ids, org_ids, S.toSim.ids, S.boxes]
  have hc : ∀ x j, X.cp n x j = D.cp n x j := fun x j => by
    rw [cp_ids, cp_ids, T.toSim.ids, ho]
  have hm : X.mv n = D.mv n := by
    funext q; rw [FamDiagram.mv_plain n hX.1, FamDiagram.mv_plain n hD.1]
  have ha : ∀ j q, X.at_ n j q = D.at_ n j q := fun j q => by
    simp only [FamDiagram.at_, hc, FamDiagram.cnt_plain n hX.1, FamDiagram.cnt_plain n hD.1]
  have he : ∀ q, X.endX n q = D.endX n q := fun q => by
    have hx : X.base.crossP = D.base.crossP := by
      funext b p; simp only [Diagram.crossP, S.wires]
    simp only [FamDiagram.endX, hx, S.boxes]
  have hw : X.linkWires n = D.linkWires n := by
    funext l; simp only [FamDiagram.linkWires, hm, ha, he]
  have hg : ∀ y, X.orgOf n y = D.orgOf n y := fun y => by
    rw [org_find, org_find, T.toSim.ids, ho]
  have hK : ∀ y ∈ (D.X n).nodes, y.dim = 0 ∧ y.kind ∈ ([.Z, .X, .F, .T, .Ti, .W] : List Kind) :=
    fun y hy => by
      obtain ⟨x, hx, e1, e2⟩ := nodesOf_expand D.base _ y hy
      rw [← e1, ← e2]
      exact hk x hx
  rw [famExpand_ph hX, famExpand_ph hD]
  refine ⟨?_, by simp only [T.wires, hl, hw], T.outs, T.ins⟩
  show List.Forall₂ _ ((X.X n).nodes.map (X.node n)) ((D.X n).nodes.map (D.node n))
  have := T.nodes
  generalize (X.X n).nodes = a, (D.X n).nodes = b at this hK
  induction this with
  | nil => exact .nil
  | @cons p q _ _ h _ ih =>
    refine .cons ?_ (ih fun y hy => hK y (List.mem_cons_of_mem _ hy))
    obtain ⟨hd, hkd⟩ := hK q List.mem_cons_self
    have hi : p.id = q.id := h.id
    rw [node_ph hX, node_ph hD, hi, hg]
    refine ⟨rfl, h.kind, h.dim, h.outs, h.ins, ?_⟩
    have h6 := h.ph
    unfold PhR at h6 ⊢
    unfold FamDiagram.ixAt
    simp only
    rcases hp.at_ (D.orgOf n q.id).1 (D.orgOf n q.id).2 with ⟨e1, e2⟩ | ⟨f, g, e1, e2, e3⟩
    · rw [e1, e2]; exact h6
    · rw [e1, e2]
      rw [← hd] at e3
      generalize q.kind = kd at h6 hkd
      cases kd <;> first
        | exact e3
        | trivial
        | exact absurd hkd (by decide)

end

/-! ## A side -/

/-- The closed conditions of `sideBy_ok`: `B` phase rows in all, the first `A` the same at every copy. -/
def chkBy (K : List PhI) (dl : List ℕ) (cl : List (List ℕ)) (X D : Diagram) (L : List (Port × Port))
    (F : FamDiagram) (xs R : List ℕ) (A B : ℕ) : Bool :=
  nodesI id K X.nodes D.nodes && decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
    decide (X.wires.insertionSort (wireLe · ·) = D.wires) &&
    decide (X.boxes.map noMult = D.boxes.map noMult) && decide (X.boxes ≠ []) &&
    (idxs X.nodes).all (dl.contains ·) && decide ((X.nodes.map (·.dim)).head? = some 0) &&
    decide ((D.famOf L).1.base = F.base) && decide ((D.famOf L).1.links = F.links) &&
    decide ((D.famOf L).2 = xs) && F.pairs.isEmpty && F.dim.isEmpty && F.legs.isEmpty &&
    decide (Facing F.base) && decide (F.base.outs.map F.base.legChain = cl) &&
    decide (FamWired F) && decide F.FamFit && decide F.FamTyped && decide (F.ThinIds xs) &&
    decide (R ≠ []) && decide (∀ m ∈ X.nodes, m.ph % 4 = 0 ∧ m.kind ≠ .B ∧ m.kind ≠ .S) &&
    decide (∀ m ∈ D.nodes, m.ph < B ∧ m.dim = 0) &&
    decide (∀ m ∈ F.base.nodes, m.dim = 0 ∧ m.kind ∈ ([.Z, .X, .F, .T, .Ti, .W] : List Kind)) &&
    decide (0 < A) && decide (∀ q ∈ X.nodes.zip D.nodes, reader R q.1 = true → A ≤ q.2.ph) &&
    spiders R X.nodes

/-- The phase rows of the diagram `D` for the spiders of `X` named in `R`, at each copy. -/
def rowsBy (R : List ℕ) (r : ℕ) (X D : List DNode) : List (ℕ × Ix) :=
  ((X.zip D).filter fun q => reader R q.1).map fun q => (q.2.id, fun _ c => q.2.ph + r * c)

theorem Sim.envs {E' E E₁' E₁ : Env} {X D : Diagram} (S : Sim E' E X D) (hd' : E₁'.dimv = E'.dimv)
    (hd : E₁.dimv = E.dimv) (hc' : E₁'.coef = E'.coef) (hc : E₁.coef = E.coef)
    (hp' : ∀ m ∈ X.nodes, E₁'.phase m.ph = E'.phase m.ph)
    (hp : ∀ m ∈ D.nodes, E₁.phase m.ph = E.phase m.ph) : Sim E₁' E₁ X D := by
  refine ⟨?_, S.wires, S.outs, S.ins⟩
  have := S.nodes
  generalize X.nodes = a, D.nodes = b at this hp' hp
  induction this with
  | nil => exact .nil
  | @cons p q _ _ h _ ih =>
    refine .cons ?_ (ih (fun m hm => hp' m (List.mem_cons_of_mem _ hm)) fun m hm =>
      hp m (List.mem_cons_of_mem _ hm))
    refine ⟨h.id, h.kind, by rw [hd', hd]; exact h.dim, by rw [hd', hd]; exact h.outs,
      by rw [hd', hd]; exact h.ins, ?_⟩
    have h6 := h.ph
    unfold PhR at h6 ⊢
    rw [hd', hd, hc', hc, hp' p List.mem_cons_self, hp q List.mem_cons_self]
    exact h6

theorem reader_sub (R : List ℕ) (f : ℕ → ℕ) {m : DNode} (h : m.kind ≠ .B ∧ m.kind ≠ .S) :
    reader R (subN f m) = reader R m ∧ (subN f m).ph = m.ph := by
  have : (subN f m).ph = m.ph := by
    unfold subN; simp only [h.1, h.2, or_self, if_false]
  refine ⟨?_, this⟩
  unfold reader
  rw [this]
  rfl

theorem spiders_sub {R : List ℕ} (f : ℕ → ℕ) {ms : List DNode} (h : ∀ m ∈ ms, m.kind ≠ .B ∧ m.kind ≠ .S)
    (hs : spiders R ms = true) : spiders R (ms.map (subN f)) = true := by
  simp only [spiders, List.all_eq_true, List.any_eq_true] at hs ⊢
  intro g hg
  obtain ⟨m, hm, hr⟩ := hs g hg
  exact ⟨_, List.mem_map_of_mem hm, by rw [(reader_sub [g] f (h m hm)).1]; exact hr⟩

theorem rows_like {S : ℕ → Src} {e : ℕ → Env} {f : ℕ → ℕ} {R : List ℕ} {A r n : ℕ}
    (hd : ∀ c, (e c).dimv = (e 0).dimv) (hA : ∀ j, ∀ i < A, (e j).phase i = (e 0).phase i) :
    ∀ (ms ns : List DNode), (∀ c, List.Forall₂ (NodeR id (S c).env (e c)) (ms.map (subN f)) ns) →
      (∀ m ∈ ms, m.ph % 4 = 0 ∧ m.kind ≠ .B ∧ m.kind ≠ .S) → (∀ m ∈ ns, m.ph < A + r ∧ m.dim = 0) →
      (∀ q ∈ ms.zip ns, reader R q.1 = true → A ≤ q.2.ph) →
      PhLike (envBy S) (joinEnv A r e) n (byCopy R (ms.map (subN f))) (rowsBy R r ms ns)
  | [], _, _, _, _, _ => .nil
  | m :: ms, [], h, _, _, _ => by have := h 0; simp at this
  | m :: ms, q :: ns, h, h1, h2, h3 => by
    have h' := fun c => List.forall₂_cons.1 (h c)
    have ih := rows_like (n := n) hd hA ms ns (fun c => (h' c).2)
      (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
      (fun a ha => h3 a (List.mem_cons_of_mem _ ha))
    obtain ⟨m0, m1⟩ := h1 m List.mem_cons_self
    obtain ⟨q0, q1⟩ := h2 q List.mem_cons_self
    obtain ⟨r1, r2⟩ := reader_sub R f m1
    unfold byCopy rowsBy at ih ⊢
    simp only [List.map_cons, List.filter_cons, List.zip_cons_cons, r1]
    cases hr : reader R m with
    | false => simpa using ih
    | true =>
      simp only [if_true, List.map_cons]
      refine .cons ⟨(h' 0).1.id, fun c k hk => ?_⟩ ih
      have hA' := h3 (m, q) (by simp) hr
      have hj := join_phase hA c q0
      unfold phx at hj
      rw [if_neg (by simpa using hA')] at hj
      have hk' : k < (e c).dimv q.dim := by rw [q1, hd c]; exact hk
      have h6 := (h' c).1.ph
      have hkd : q.kind = .Z ∨ q.kind = .X := by
        have e1 : m.kind = q.kind := (h' c).1.kind
        unfold reader at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [← e1]; exact hr.1
      show ex ((envBy S).phase (4 * Nat.pair ((subN f m).ph / 4) c + 3) k) =
        ex ((joinEnv A r e).phase (q.ph + r * c) k)
      rw [hj, r2]
      have hE : (envBy S).phase (4 * Nat.pair (m.ph / 4) c + 3) = (S c).env.phase m.ph := by
        show (if _ then _ else _) = _
        rw [if_pos (by omega), show (4 * Nat.pair (m.ph / 4) c + 3) / 4 = Nat.pair (m.ph / 4) c by omega,
          Nat.unpair_pair]
        simp only
        rw [show 4 * (m.ph / 4) = m.ph by omega]
      rw [hE]
      unfold PhR at h6
      rw [r2] at h6
      rcases hkd with hkd | hkd <;> rw [hkd] at h6 <;> exact h6 k hk'

/-- The conditions on a text that names an index, `t'` without it. -/
theorem readBy_of {vs : List (String × ℕ)} {js : List String} {cs : ℕ → List (ℕ × ℕ)} {t t' : String}
    {l l' : List Char} {S : ℕ → Src} {R : List ℕ} (ht : t = String.ofList l) (ht' : t' = String.ofList l')
    (hv : ∀ c, codes (vs ++ js.map (·, c)) = some (cs c)) (hr : ∀ c, readC (cs c) l' = some (S c))
    (hg : (gaps l 0).isSome = true) (hs : inScope (lines (lex l 0 0 0)) = true)
    (hR : R = readers (lines (lex l 0 0 0)))
    (hj : js.map (fun j => code j.toList) = ((lines (lex l 0 0 0)).filterMap indexOf).dedup)
    (hb : lines (lex l' 0 0 0) = (lines (lex l 0 0 0)).map unindexed) : ReadBy vs t S R := by
  have e : t.toList = l := by rw [ht, String.toList_ofList]
  unfold ReadBy
  simp only [e]
  refine ⟨hg, hs, hR, js, t', hj, by rw [ht', String.toList_ofList]; exact hb, fun c => ?_⟩
  rw [ht', readAt_ofList (hv c)]
  exact hr c

/-- A text whose phases read the copy index, against `(F.famExpand k).thinAll xs`. -/
theorem sideBy_ok {vs : List (String × ℕ)} {t : String} {S : ℕ → Src} {X₀ D : Diagram} {F : FamDiagram}
    {xs R : List ℕ} {L : List (Port × Port)} {k A r : ℕ} {e : ℕ → Env} {K : List PhI} {dl : List ℕ}
    {cl : List (List ℕ)} {sc : List Ex} {ec : List (Ex × ℕ)} {C : ℕ → List PhC}
    (hS : ReadBy vs t S R) (hc : chkBy K dl cl X₀ D L F xs R A (A + r) = true)
    (hF : F.ph = rowsBy R r X₀.nodes D.nodes) (hd : ∀ c, (e c).dimv = (e 0).dimv)
    (hA : ∀ j, ∀ i < A, (e j).phase i = (e 0).phase i) (h0 : ∀ j, (e 0).phase 0 j = 0)
    (ho : OwnS (S 0) false false sc ec) (hX : ∀ c, (S c).dia = subD (e 0).dimv (fun _ => k) X₀)
    (hl : (S 0).links.map (·.2) = L) (hlo : (S 0).loops = []) (hz : (S 0).phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < (e 0).dimv i) (hK : ∀ c, K.map (PhI.cls (S c)) = C c)
    (hD : ∀ c, K.map (PhI.dimS (e c) (S c)) = K.map fun p => (e c).dimv p.2.1)
    (hC : ∀ c, ∀ p ∈ C c, p.OK (e c)) :
    SideBy vs (outN (fun _ => k) cl) t (joinEnv A r e) (totL sc ec) ((F.famExpand k).thinAll xs) := by
  simp only [chkBy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, p1⟩, p3⟩,
    p4⟩, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hc
  have hN : ∀ c, (S c).nodes = X₀.nodes.map (subN (e 0).dimv) := fun c => congrArg Diagram.nodes (hX c)
  have hn : ∀ c, List.Forall₂ (NodeR id (S c).env (e c)) (X₀.nodes.map (subN (e 0).dimv)) D.nodes :=
    fun c => by
      rw [← hd c]
      exact nodesI_ok (env_dimv (S c)) (PhI.ok_of (hK c) (hD c) (hC c)) _ _ h1 fun i hi => by
        rw [hd c]; exact hpos i (h8 i hi)
  have hB : (S 0).boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes (hX 0)
  have R₀ : Sim (S 0).env (e 0) (S 0).srt D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show List.Forall₂ _ (S 0).nodes _
      rw [hN]; exact hn 0
    · show (S 0).wires.insertionSort _ = _
      rw [show (S 0).wires = X₀.wires from congrArg Diagram.wires (hX 0)]; exact h4
    · exact (congrArg Diagram.outs (hX 0)).trans h2
    · exact (congrArg Diagram.ins (hX 0)).trans h3
  have hj : ∀ i < A + r, (joinEnv A r e).phase i = (e 0).phase i := fun i hi => by
    have := join_phase hA 0 hi
    unfold phx at this
    simpa using this
  have R₁ : Sim (envBy S) (joinEnv A r e) (S 0).srt D := by
    refine R₀.envs rfl rfl rfl rfl (fun m hm => ?_) fun m hm => hj _ (g3 m hm).1
    have hm' : m ∈ X₀.nodes.map (subN (e 0).dimv) := by rw [← hN 0]; exact hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨a0, a1⟩ := g2 a ha
    rw [(reader_sub R _ a1).2]
    show (if a.ph % 4 = 3 then _ else _) = _
    rw [if_neg (by omega)]
  have hd0 : (envBy S).dimv 0 = (joinEnv A r e).dimv 0 := head_dim (E := e 0) (hN 0) h9
  have h0' : ∀ j, (joinEnv A r e).phase 0 j = 0 := fun j => by rw [hj 0 (by omega)]; exact h0 j
  have hph : ∀ j, ex ((envBy S).phase 0 j) = ex ((joinEnv A r e).phase 0 j) := fun j => by
    rw [hj 0 (by omega)]
    exact zero_phase (E := e 0) h0 hz j
  have hb : (S 0).srt.boxes.map noMult = D.boxes.map noMult := by
    show (S 0).boxes.map noMult = _
    rw [hB, List.map_map, ← h5]
    exact List.map_congr_left fun b _ => rfl
  obtain ⟨T, T1, T2⟩ := R₁.famOf hd0 hph hb L
  have T' : SimB (envBy S) (joinEnv A r e) ((S 0).srt.famOf L).1.base F.base := by rw [← h10]; exact T
  have hP : PhLike (envBy S) (joinEnv A r e) k (byCopy R (S 0).nodes) F.ph := by
    rw [hN 0, hF]
    exact rows_like hd hA _ _ hn g2 g3 g6
  have M : Sim (envBy S) (joinEnv A r e)
      ((({ ((S 0).srt.famOf L).1 with ph := byCopy R (S 0).nodes } : FamDiagram).famExpand k).thinAll
        ((S 0).srt.famOf L).2) ((F.famExpand k).thinAll xs) := by
    rw [T2, h12]
    exact (SimB.famPh (X := { ((S 0).srt.famOf L).1 with ph := byCopy R (S 0).nodes }) T'
      ⟨rfl, rfl, rfl⟩ ⟨p1, p3, p4⟩ (T1.trans h11) k hP g4).thinAll xs
  have hfl : flatBy S R = some ((({ ((S 0).srt.famOf L).1 with ph := byCopy R (S 0).nodes } :
      FamDiagram).famExpand k).thinAll ((S 0).srt.famOf L).2) := by
    unfold flatBy
    match hx : X₀.boxes, h6 with
    | b :: bs, _ =>
      rw [hB, hx, hl]
      simp only [List.map_cons]
      have hm : ((bs.map (nb fun _ => k)).all fun c => Nat.beq c.mult (nb (fun _ => k) b).mult) = true :=
        List.all_eq_true.2 fun a ha => by
          obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
          exact Nat.beq_refl _
      rw [if_pos ⟨hm, hlo, by rw [hN 0]; exact spiders_sub _ (fun a ha => (g2 a ha).2) g7⟩]
      rfl
  have hG := (FamDiagram.fam_thin f4 f5 f6 (joinEnv A r e) h0' k).good
  refine ⟨S, R, envBy S, _, hS, once_ok ho.once, ho.good, ho.mixed, ?_, placed_of (M.good hG), ?_,
    M.bdims hd0, ho.upt, fun σ _ => M.eval hd0 σ⟩
  · unfold MeansBy
    rw [if_neg g1]
    exact ⟨rfl, hfl⟩
  · rw [M.outs, outs_thinAll, famExpand_ph ⟨p1, p3, p4⟩]
    show (F.base.expandK fun _ => k).outs.length = _
    rw [outs_family f3 f4.2.1 f1, f2]

end ArchytasZX.Read
