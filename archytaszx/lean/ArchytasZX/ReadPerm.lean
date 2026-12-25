/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadHint

/-!
# Texts whose boxes the export has copied

`sideU_ok`: a closed text whose diagram without boxes is `D` up to names and the order of nodes and
wires. `pick% M T D` and `tabU% M T D` compute the order and the tables; the kernel checks both.
-/

namespace ArchytasZX.Read

open Diagram DBridge KRec

/-- `X` with the nodes at the places `r`. -/
def reord (r : List ℕ) (X : Diagram) : Diagram := { X with nodes := r.filterMap (X.nodes[·]?) }

theorem reord_perm {r : List ℕ} {X : Diagram} (hl : X.nodes.length = (reord r X).nodes.length)
    (hn : ((reord r X).nodes.map (·.id)).Nodup) : (reord r X).nodes.Perm X.nodes := by
  refine (List.Nodup.of_map _ hn).subperm (fun n h => ?_) |>.perm_of_length_le hl.le
  obtain ⟨i, -, h⟩ := List.mem_filterMap.1 h
  exact List.mem_of_getElem? h

theorem find_perm {l l' : List DNode} (h : l.Perm l') (hn : (l.map (·.id)).Nodup) (i : ℕ) :
    l.find? (fun n => n.id = i) = l'.find? fun n => n.id = i := by
  have key : ∀ {l : List DNode}, (l.map (·.id)).Nodup → ∀ n,
      l.find? (fun n => n.id = i) = some n ↔ n ∈ l ∧ n.id = i := by
    intro l hn n
    constructor
    · intro h
      exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    · rintro ⟨hm, e⟩
      cases h : l.find? (fun n => n.id = i) with
      | none => exact absurd e (by simpa using List.find?_eq_none.1 h n hm)
      | some m =>
        rw [List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) hm
          ((by simpa using List.find?_some h : m.id = i).trans e.symm)]
  have hn' := (h.map (·.id)).nodup_iff.1 hn
  refine Option.ext fun n => ?_
  rw [key hn, key hn', h.mem_iff]

theorem portDim_reord {r : List ℕ} {X : Diagram} (h : (reord r X).nodes.Perm X.nodes)
    (hn : ((reord r X).nodes.map (·.id)).Nodup) : (reord r X).portDim = X.portDim := by
  funext p
  unfold portDim
  rw [find_perm h hn]

theorem eval_reord {r : List ℕ} {X : Diagram} (h : (reord r X).nodes.Perm X.nodes)
    (hn : ((reord r X).nodes.map (·.id)).Nodup) (E : Env) (σ : ℕ → ℕ) :
    (reord r X).eval E σ = X.eval E σ := by
  have hv : ∀ τ, (reord r X).value σ τ = X.value σ τ := fun _ => rfl
  have hw : (reord r X).wireDim = X.wireDim := by
    funext j
    unfold wireDim
    rw [portDim_reord h hn]
    rfl
  unfold Diagram.eval
  rw [hw]
  congr 1
  funext τ
  rw [hv]
  exact (h.map _).prod_eq

/-! ## Nodes with names in any order -/

/-- The names of `ms` are those of `ns` renamed and are in no place of the bit list `u`, and all
different. -/
noncomputable def idsK (ν : ℕ → ℕ) (ms ns : List DNode) : ℕ → Bool :=
  List.rec (motive := fun _ => List DNode → ℕ → Bool)
    (fun ns _ => List.rec true (fun _ _ _ => false) ns)
    (fun m _ ih ns => List.rec (fun _ => false) (fun n ns _ u =>
      andK (Nat.beq m.id (ν n.id)) (andK (Nat.beq (Nat.land (Nat.shiftRight u m.id) 1) 0)
        (ih ns (Nat.lor u (Nat.shiftLeft 1 m.id))))) ns) ms ns

theorem idsK_ok {ν : ℕ → ℕ} : ∀ (ms ns : List DNode) (u : ℕ), idsK ν ms ns u = true →
    ms.map (·.id) = ns.map (fun n => ν n.id) ∧ (ms.map (·.id)).Nodup ∧
      ∀ m ∈ ms, u.testBit m.id = false
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => absurd h Bool.false_ne_true
  | _ :: _, [], _, h => absurd h Bool.false_ne_true
  | m :: ms, n :: ns, u, h => by
    have h' : andK _ (andK _ (idsK ν ms ns _)) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨i1, i2, i3⟩ := idsK_ok ms ns _ h3
    have h2' : u >>> m.id &&& 1 = 0 := h2
    have hu : ∀ i, (u ||| 1 <<< m.id).testBit i = false → u.testBit i = false ∧ i ≠ m.id := by
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
      refine ⟨hi.1, fun e => ?_⟩
      have := hi.2
      rw [e, Nat.testBit_shiftLeft] at this
      simp at this
    refine ⟨by rw [List.map_cons, List.map_cons, i1, h1], ?_, fun a ha => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, i2⟩
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
      exact (hu _ (i3 a ha)).2 e
    · rcases List.mem_cons.1 ha with rfl | ha
      · rw [Nat.testBit, Nat.land_comm, h2']
        rfl
      · exact (hu _ (i3 a ha)).1

/-- `ms` with the names of `ns`. -/
def withIds (ms ns : List DNode) : List DNode := ms.zipWith (fun m n => { m with id := n.id }) ns

theorem withIds_ok {E' E : Env} {ν : ℕ → ℕ} : ∀ {ms ns : List DNode},
    ms.map (·.id) = ns.map (fun n => ν n.id) → List.Forall₂ (NodeR id E' E) (withIds ms ns) ns →
      List.Forall₂ (NodeR ν E' E) ms ns
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | m :: ms, n :: ns, h, H => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨a, b⟩ := List.forall₂_cons.1 (show List.Forall₂ (NodeR id E' E)
      ({ m with id := n.id } :: withIds ms ns) (n :: ns) from H)
    exact .cons ⟨h.1, a.kind, a.dim, a.outs, a.ins, a.ph⟩ (withIds_ok h.2 b)

/-- `chk` for a diagram with names in any order. -/
noncomputable def chkN (T : Tab) (dv : ℕ → ℕ) (phb : Bool → ℕ → ℕ → ℕ → Bool) (X D : Diagram) :
    Bool :=
  andK (goN id dv phb (withIds X.nodes D.nodes) D.nodes 0 0 T.c) (andK (idsK T.ν X.nodes D.nodes 0)
    (andK (goD T.pk T.P T.K D.wires 0)
    (andK (goW T.ν T.pk T.π T.ρ T.s T.P T.K T.W X.wires 0) (andK (Nat.beq (lenK D.wires) T.W)
      (andK (eqP T.ν X.outs D.outs) (andK (eqP T.ν X.ins D.ins)
        (Nat.beq (Nat.add (Nat.add (lenK D.outs) (lenK D.ins)) (Nat.mul 2 T.W)) T.c)))))))

theorem matches_of_chkN {T : Tab} {dv : ℕ → ℕ} {phb : Bool → ℕ → ℕ → ℕ → Bool} {X D : Diagram}
    {E' E : Env} (hw : Wired D ∨ ∃ L off, D.check L off = true) (hd : E.dimv = dv)
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb)
    (h : chkN T dv phb X D = true) : Matches E' X E D T.ν T.π T.s := by
  simp only [chkN, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq, eqP, decide_eq_true_eq] at h
  obtain ⟨h1, h0, h2, h3, h4, h5, h6, h7⟩ := h
  have n := goN_ok hd hg hp _ _ _ _ _ h1
  obtain ⟨e1, e2, -⟩ := idsK_ok _ _ _ h0
  obtain ⟨w1, w2⟩ := goW_ok _ _ h3
  have hD := goD_ok _ _ h2
  have hids : (D.nodes.map (·.id)).Nodup :=
    List.pairwise_map.2 (n.inc.imp fun h => Nat.ne_of_lt h.1)
  have hlen : X.wires.length = D.wires.length := by omega
  have hends : (ends D).length = D.outs.length + D.ins.length + 2 * D.wires.length := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, Diagram.bnd, List.length_append]
  have hw' : Wired D := hw.elim id fun ⟨_, _, hc⟩ =>
    wired_of_check hc hids (by rw [n.sum, hends, h4, ← h7]; rfl)
  refine ⟨hw', ?_, withIds_ok e1 n.all, h5, h6, hlen,
    fun j hj => ?_, fun i hi j hj e => ?_, fun j hj hj' => ?_⟩
  · intro a ha b hb e
    rw [e1] at e2
    exact congrArg (·.id) (List.inj_on_of_nodup_map e2 ha hb e)
  · have := (w2 j (by omega)).1
    simpa [h4] using this
  · have a := (w2 i (by omega)).2.1
    have b := (w2 j (by omega)).2.1
    simp only [Nat.zero_add] at a b
    rw [← a, ← b, e]
  · obtain ⟨a, b, c, d⟩ := hD (T.π j) hj'
    simp only [Nat.zero_add] at c d
    have := (w2 j hj).2.2 _ _ a b (by simpa using c) (by simpa using d)
    simpa using this

/-! ## Copied diagrams -/

/-- A text whose copied diagram, its nodes in the order `r`, is `D`. -/
noncomputable def chkCopy (T : Tab) (r : List ℕ) (dv : ℕ → ℕ) (PL : List PhC) (sc : List Ex)
    (ec : List (Ex × ℕ)) (m g : Bool) (D : Diagram) (o : Option Src) : Bool :=
  Option.rec false (fun S => andK (ownB S.phases sc ec g S) (andK S.onceb
    (Option.rec false (fun X => andK (Nat.beq (lenK X.nodes) (lenK (reord r X).nodes))
      (chkN T dv (phbL PL dv S) (reord r X) D)) (S.meant m)))) o

theorem sideM_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {r : List ℕ} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {t : String} {l : List Char} (hw : Wired D)
    (hdim : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkCopy T r E.dimv PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D := by
  subst ht
  cases hr : readC cs l with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some S =>
    rw [hr] at h
    cases hx : (S.meant m) with
    | none =>
      have h' : andK (ownB S.phases sc ec g S) (andK S.onceb (Option.rec false _ (S.meant m))) =
        true := h
      rw [hx] at h'
      simp [andK_eq] at h'
    | some X =>
      have h' : andK (ownB S.phases sc ec g S) (andK S.onceb (Option.rec false
        (fun X => andK (Nat.beq (lenK X.nodes) (lenK (reord r X).nodes))
          (chkN T E.dimv (phbL PL E.dimv S) (reord r X) D)) (S.meant m))) = true := h
      rw [hx] at h'
      simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq] at h'
      obtain ⟨h1, h2, h3, h4⟩ := h'
      obtain ⟨o1, o2, o3⟩ := own_ok (m := m) h1
      have M := matches_of_chkN (.inl hw) rfl (env_dimv S) (phbL_ok hp) h4
      have hn := M.idsS
      have P := reord_perm h3 hn
      refine ⟨S, X, by rw [readAt_ofList hv, hr], once_ok h2, o1, o2, hx,
        ⟨(P.map (·.id)).nodup_iff.1 hn, M.placed.2.trans (P.flatMap_right _)⟩,
        (congrArg List.length M.outs).trans (List.length_map _), ?_, o3.trans hs, fun σ _ => ?_⟩
      · have hb : X.bdims = (reord r X).bdims := by
          unfold Diagram.bdims
          rw [portDim_reord P hn]
          rfl
        rw [hb]
        unfold Diagram.bdims
        rw [M.bnd, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun p hp => M.portDim (List.mem_append_left _ hp)
      · rw [← eval_reord P hn]
        exact M.eval hdim σ

theorem wired_of_chkCopy {T : Tab} {r : List ℕ} {E : Env} {PL : List PhC} {sc : List Ex}
    {ec : List (Ex × ℕ)} {m g : Bool} {D : Diagram} {L : List (ℕ × ℕ)} {off : ℕ} {o : Option Src}
    (hc : D.check L off = true) (hp : ∀ p ∈ PL, p.OK E)
    (h : chkCopy T r E.dimv PL sc ec m g D o = true) : Wired D := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some S =>
    have h' : andK (ownB S.phases sc ec g S) (andK S.onceb (Option.rec false
      (fun X => andK (Nat.beq (lenK X.nodes) (lenK (reord r X).nodes))
        (chkN T E.dimv (phbL PL E.dimv S) (reord r X) D)) (S.meant m))) = true := h
    cases hx : (S.meant m) with
    | none => rw [hx] at h'; simp [andK_eq] at h'
    | some X =>
      rw [hx] at h'
      simp only [andK_eq, Bool.and_eq_true] at h'
      exact (matches_of_chkN (.inr ⟨_, _, hc⟩) rfl (env_dimv S) (phbL_ok hp) h'.2.2.2).wired

theorem sideU_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {r : List ℕ} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {L : List (ℕ × ℕ)} {off : ℕ} {t : String} {l : List Char}
    (hc : D.check L off = true) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkCopy T r E.dimv PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D := by
  refine sideM_ok hv (wired_of_chkCopy hc hp h) (fun w hw => ?_) hp hs ht h
  simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.2 w hw

theorem side_reord {vs : List (String × ℕ)} {m g : Bool} {o : ℕ} {t : String} {E : Env} {s : ℂ}
    {D : Diagram} {q : List ℕ} (hl : D.nodes.length = (reord q D).nodes.length)
    (hW : WF (reord q D)) (h : SideAt vs m g o t E s (reord q D)) : SideAt vs m g o t E s D := by
  obtain ⟨S, x, a1, a2, a3, a4, a5, a0, a6, a7, a8, a9⟩ := h
  have P := reord_perm hl hW.ids
  have hb : (reord q D).bdims = D.bdims := by
    unfold Diagram.bdims
    rw [portDim_reord P hW.ids]
    rfl
  refine ⟨S, x, a1, a2, a3, a4, a5, a0, a6, a7.trans (by rw [hb]), a8, fun σ hσ => ?_⟩
  rw [a9 σ ((inRange_iff (by rw [hb]) σ).1 hσ), eval_reord P hW.ids]

/-- A text against a diagram whose nodes are listed in any order. -/
theorem sideV_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {r q : List ℕ} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {t : String} {l : List Char}
    (hq : D.nodes.length = (reord q D).nodes.length) (hW : WF (reord q D))
    (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l)
    (h : chkCopy T r E.dimv PL sc ec m g (reord q D) (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D :=
  side_reord hq hW (sideM_ok hv (wired_of_WF hW) hW.wdim hp hs ht h)

/-! ## Hints -/

/-- A partial match: the place in `X` of each place of `D`, and phase indices of `D` by those of
`X`, or for `back` the other way round. -/
structure Part where
  at_ : Std.HashMap ℕ ℕ := {}
  used : Std.HashSet ℕ := {}
  ph : Std.HashMap ℕ ℕ := {}

/-- The node at place `j` of `D` put at place `i` of `X`, and all nodes reached from there. -/
partial def grow (back : Bool) (E' : ℕ → ℕ) (E : ℕ → ℕ) (X D : Array DNode)
    (wX wD : Std.HashMap (ℕ × Bool × ℕ) (ℕ × Bool × ℕ)) :
    List (ℕ × ℕ) → Part → Option Part
  | [], P => some P
  | (j, i) :: todo, P =>
    match P.at_[j]? with
    | some i' => if i = i' then grow back E' E X D wX wD todo P else none
    | none => do
      let m ← X[i]?
      let n ← D[j]?
      guard !(P.used.contains i)
      guard (m.kind == n.kind && E' m.dim == E n.dim && m.outs.map E' == n.outs.map E &&
        m.ins.map E' == n.ins.map E)
      let two := n.kind == .B || n.kind == .S
      guard (if two then E' m.ph == E n.ph else if back then P.ph.getD n.ph m.ph == m.ph
        else P.ph.getD m.ph n.ph == n.ph)
      let legs := (List.range n.outs.length).map (true, ·) ++ (List.range n.ins.length).map (false, ·)
      let next ← legs.filterMapM fun (o, p) =>
        match wD[(j, o, p)]?, wX[(i, o, p)]? with
        | none, none => some none
        | some a, some b => if a.2 = b.2 then some (some (a.1, b.1)) else none
        | _, _ => none
      grow back E' E X D wX wD (next ++ todo)
        { at_ := P.at_.insert j i, used := P.used.insert i, ph := if two then P.ph
            else if back then P.ph.insert n.ph m.ph else P.ph.insert m.ph n.ph }

/-- The place in `X` of each node of `D`. -/
def match_ (back : Bool) (E' E : ℕ → ℕ) (X D : Diagram) : Option (Array ℕ) := do
  let place (Y : Diagram) : Std.HashMap ℕ ℕ :=
    Y.nodes.zipIdx.foldl (fun h q => h.insert q.1.id q.2) {}
  let ends (Y : Diagram) : Std.HashMap (ℕ × Bool × ℕ) (ℕ × Bool × ℕ) :=
    let at_ := place Y
    let key (p : Port) := (at_.getD p.node 0, p.out, p.pos)
    Y.wires.foldl (fun h w => (h.insert (key w.1) (key w.2)).insert (key w.2) (key w.1)) {}
  let pX := place X
  let pD := place D
  let aX := X.nodes.toArray
  let aD := D.nodes.toArray
  let wX := ends X
  let wD := ends D
  guard (X.bnd.length = D.bnd.length ∧ aX.size = aD.size ∧
    X.bnd.map (fun p => (p.out, p.pos)) = D.bnd.map fun p => (p.out, p.pos))
  let P ← grow back E' E aX aD wX wD
    ((D.bnd.zip X.bnd).map fun q => (pD.getD q.1.node 0, pX.getD q.2.node 0)) {}
  let P ← (List.range aD.size).foldlM (fun P j =>
    if P.at_.contains j then some P
    else (List.range aX.size).findSome? fun i =>
      if P.used.contains i then none else grow back E' E aX aD wX wD [(j, i)] P) P
  return (Array.range aD.size).map fun j => P.at_.getD j 0

open Lean Elab Term Meta

/-- The copied diagram of a text, the diagram it is matched with, and the places. -/
def hintU (m t d : Ident) (e : Term) : TermElabM (Diagram × Diagram × Array ℕ) := do
  let S := (← srcOf t).up (m.getId == `true)
  let some X := S.flat | throwError "the text {t} has no diagram without boxes"
  let D ← diaOf d
  let dv ← instantiateMVars (← elabTermEnsuringType e (← mkArrow (mkConst ``Nat) (mkConst ``Nat)))
  synthesizeSyntheticMVarsNoPostponing
  let ds := (D.nodes.flatMap fun n => n.dim :: n.ph :: (n.outs ++ n.ins)).eraseDups
  let vals ← ds.mapM fun i => do
    match Kernel.whnf (← getEnv) {} (.app dv (mkNatLit i)) with
    | .ok v => match v.nat? <|> v.rawNatLit? with
      | some k => return (i, k)
      | none => match v with
        | .const ``Nat.zero _ => return (i, 0)
        | _ => throwError "no dimension {v}"
    | .error _ => throwError "no dimension"
  let one := (S.nodes.map (·.dim)).headD 1
  let at_ (back : Bool) := match_ back (fun i => if i = 0 then one else i)
    (fun i => (vals.lookup i).getD 0) X D
  let some a := at_ false <|> at_ true
    | throwError "the text {t} is not {d}"
  return (X, D, a)

elab "pick% " m:ident t:ident d:ident e:term:max : term => do
  let (_, _, a) ← hintU m t d e
  return toExpr a.toList

elab "tabU% " m:ident t:ident d:ident e:term:max : term => do
  let (X, D, a) ← hintU m t d e
  let Y := reord a.toList X
  let back : Std.HashMap ℕ ℕ := (Y.nodes.zip D.nodes).foldl (fun h q => h.insert q.1.id q.2.id) {}
  let port (p : Port) : Port := { p with node := back.getD p.node 0 }
  let T := mkTab { Y with wires := Y.wires.map fun w => (port w.1, port w.2) } D
  let ids := D.nodes.foldl (fun a n => max a (n.id + 1)) 1
  let nw := Nat.log2 (Y.nodes.foldl (fun a n => max a (n.id + 1)) 1) + 1
  let nm := (Y.nodes.zip D.nodes).foldl (fun a q => a.setIfInBounds q.2.id q.1.id)
    (Array.replicate ids 0)
  return toExpr { T with nm := packT nm nw, nw := nw }

elab "sort% " d:ident : term => do
  let l := (← diaOf d).nodes.zipIdx.map fun n => (n.1.id, n.2)
  return toExpr ((l.insertionSort (fun a b => a.1 ≤ b.1)).map (·.2))

elab "clsU% " m:ident t:ident d:ident e:term:max : term => do
  let (X, D, a) ← hintU m t d e
  return toExpr (mkCls (← srcOf t) (reord a.toList X) D)

end ArchytasZX.Read
