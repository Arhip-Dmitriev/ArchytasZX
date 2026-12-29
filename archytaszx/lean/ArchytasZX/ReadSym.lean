/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadOpened
import ArchytasZX.ReadPage
import ArchytasZX.ReadOuts
import ArchytasZX.ReadScal
import ArchytasZX.ReadSize

/-!
# Texts with open names

A text read at variables `d`, `n` gives a `Src` whose dimensions and counts are terms. It is written
as `subD E.dimv E.mult X₀`, `X₀` holding the indices of the exported diagram `D`; the checks run on
`X₀` and `D`, which are closed. `sideSP_ok`: a diagram without boxes. `sideSB_ok`: `expandK`.
-/

namespace ArchytasZX.Read

open Diagram DBridge KRec

/-! ## Indices for dimensions and counts -/

/-- The node with its dimension indices read by `f`. -/
def subN (f : ℕ → ℕ) (n : DNode) : DNode :=
  ⟨n.id, n.kind, f n.dim, if n.kind = .B ∨ n.kind = .S then f n.ph else n.ph, n.outs.map f, n.ins.map f⟩

/-- The diagram with its dimension indices read by `f` and its count indices by `g`. -/
def subD (f g : ℕ → ℕ) (X : Diagram) : Diagram :=
  { X with nodes := X.nodes.map (subN f), boxes := X.boxes.map (nb g) }

/-- A phase pair: whether weights, the dimension index, the text's phase index, the diagram's. -/
abbrev PhI := Bool × ℕ × ℕ × ℕ

/-- What a pair says. -/
def PhI.OK (E' E : Env) : PhI → Prop
  | (false, d, a, b) => ∀ k < E.dimv d, ex (E'.phase a k) = ex (E.phase b k)
  | (true, d, a, b) => ∀ k < E.dimv d, E'.coef a k = E.coef b k

/-- One node against one, by indices. -/
def nodeI (ν : ℕ → ℕ) (K : List PhI) (m n : DNode) : Bool :=
  decide (m.id = ν n.id ∧ m.kind = n.kind ∧ m.dim = n.dim ∧ m.outs = n.outs ∧ m.ins = n.ins) &&
  match n.kind with
  | .Z | .X => decide ((false, n.dim, m.ph, n.ph) ∈ K)
  | .ZW => decide ((true, n.dim, m.ph, n.ph) ∈ K)
  | .B | .S => decide (m.ph = n.ph)
  | .F | .T | .Ti | .W => true
  | _ => false

def nodesI (ν : ℕ → ℕ) (K : List PhI) : List DNode → List DNode → Bool
  | [], [] => true
  | m :: ms, n :: ns => nodeI ν K m n && nodesI ν K ms ns
  | _, _ => false

/-- The dimension indices of nodes. -/
def idxs (ns : List DNode) : List ℕ :=
  ns.flatMap fun n => n.dim :: ((if n.kind = .B ∨ n.kind = .S then [n.ph] else []) ++ n.outs ++ n.ins)

theorem nodeI_ok {E' E : Env} {ν : ℕ → ℕ} {K : List PhI} (hg : ∀ x, 0 < x → E'.dimv x = x)
    (hp : ∀ p ∈ K, p.OK E' E) {m n : DNode} (h : nodeI ν K m n = true)
    (hi : ∀ i ∈ idxs [m], 0 < E.dimv i) : NodeR ν E' E (subN E.dimv m) n := by
  simp only [nodeI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  simp only [idxs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.mem_append] at hi
  have hl : ∀ l : List ℕ, (∀ i ∈ l, 0 < E.dimv i) → (l.map E.dimv).map E'.dimv = l.map E.dimv :=
    fun l hl => by rw [List.map_map]; exact List.map_congr_left fun i h => hg _ (hl i h)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · show E'.dimv (E.dimv m.dim) = _
    rw [hg _ (hi _ (.inl rfl)), h3]
  · show (m.outs.map E.dimv).map E'.dimv = _
    rw [hl _ fun i h => hi i (.inr (.inl (.inr h))), h4]
  · show (m.ins.map E.dimv).map E'.dimv = _
    rw [hl _ fun i h => hi i (.inr (.inr h)), h5]
  · unfold PhR subN
    rw [h2]
    have hph : n.kind = .B ∨ n.kind = .S → 0 < E.dimv m.ph := fun h =>
      hi _ (.inr (.inl (.inl (by rw [if_pos (h2 ▸ h)]; exact List.mem_singleton_self _))))
    generalize hk : n.kind = k at h6 hph
    cases k <;> simp only [reduceCtorEq, or_self, or_true, true_or, if_true, if_false,
      decide_eq_true_eq, Bool.false_eq_true] at h6 hph ⊢
    case Z => exact hp _ h6
    case X => exact hp _ h6
    case ZW => exact hp _ h6
    case B => rw [hg _ (hph trivial), h6]
    case S => rw [hg _ (hph trivial), h6]

theorem nodesI_ok {E' E : Env} {ν : ℕ → ℕ} {K : List PhI} (hg : ∀ x, 0 < x → E'.dimv x = x)
    (hp : ∀ p ∈ K, p.OK E' E) : ∀ ms ns, nodesI ν K ms ns = true → (∀ i ∈ idxs ms, 0 < E.dimv i) →
      List.Forall₂ (NodeR ν E' E) (ms.map (subN E.dimv)) ns
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => absurd h Bool.false_ne_true
  | _ :: _, [], h, _ => absurd h Bool.false_ne_true
  | m :: ms, n :: ns, h, hi => by
    simp only [nodesI, Bool.and_eq_true] at h
    simp only [idxs, List.flatMap_cons, List.mem_append] at hi
    refine .cons (nodeI_ok hg hp h.1 fun i h => hi i (.inl ?_))
      (nodesI_ok hg hp ms ns h.2 fun i h => hi i (.inr h))
    simpa [idxs] using h

/-! ## Phases -/

/-- The class of a pair, with the entries of the text. -/
def PhI.cls (S : Src) (p : PhI) : PhC :=
  (p.1, (S.phases.lookup (p.2.2.1 / 4)).getD [], p.2.2.1 % 4, p.2.1, p.2.2.2)

/-- The dimension at which the text conjugates the phases of a pair. -/
def PhI.dimS (E : Env) (S : Src) (p : PhI) : ℕ :=
  if p.2.2.1 % 4 < 2 ∨ ((S.phases.lookup (p.2.2.1 / 4)).getD []).isEmpty = true then E.dimv p.2.1
  else S.dimOf p.2.2.1

theorem PhI.ok_of {E : Env} {S : Src} {K : List PhI} {C : List PhC} (h : K.map (PhI.cls S) = C)
    (hd : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    ∀ p ∈ K, p.OK S.env E := by
  intro p hp
  have hc := hC _ (h ▸ List.mem_map_of_mem hp)
  have hv := List.map_inj_left.1 hd p hp
  obtain ⟨w, d, a, b⟩ := p
  cases w
  · intro k hk
    rw [← hc k hk]
    congr 1
    show (if a % 4 = 0 then _ else if a % 4 = 1 then _ else _) = _
    unfold phv
    split_ifs with h3 h4
    · rfl
    · rfl
    · simp only [PhI.dimS] at hv
      split_ifs at hv with h5
      · have h6 : ∀ j, phaseAt ((S.phases.lookup (a / 4)).getD []) j = 0 := fun j => by
          rw [List.isEmpty_iff.1 (h5.resolve_left (by omega))]
          simp [phaseAt, at_]
        simp only [h6]
      · simp only [← hv]
        rfl
  · exact fun k hk => hc k hk

/-! ## The sides -/

/-- What a text's own part must be. -/
structure OwnS (S : Src) (m g : Bool) (sc : List Ex) (ec : List (Ex × ℕ)) : Prop where
  once : S.onceb = true
  mixed : S.mixed = g
  typed : S.wires.map (fun w => S.dia.portDim w.1) = S.wires.map fun w => S.dia.portDim w.2
  fit : (S.outs.all (·.out) && S.ins.all (!·.out) && S.fit) = true
  scalar : S.scalar = sc
  copies : S.eachC = ec

theorem OwnS.good {S : Src} {m g : Bool} {sc : List Ex} {ec : List (Ex × ℕ)} (h : OwnS S m g sc ec) :
    S.good := by
  have h5 := h.fit
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
  exact ⟨fun w hw => congrArg _ (List.map_inj_left.1 h.typed w hw), h5.1.1, h5.1.2, h5.2⟩

theorem OwnS.upt {S : Src} {m g : Bool} {sc : List Ex} {ec : List (Ex × ℕ)} (h : OwnS S m g sc ec) :
    S.upt m = if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec := by
  have : S.tot = totL sc ec := by
    rw [← h.scalar, ← h.copies]
    simp [Src.tot, totL, Src.eachC, Function.comp_def]
  simp [Src.upt, this]

/-- The diagram of a text by indices against `D`, `expandK`. -/
def chkSB (K : List PhI) (dl : List ℕ) (cl : List (List ℕ)) (X D : Diagram) : Bool :=
  nodesI id K X.nodes D.nodes && decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
    X.wires.all (fun w => D.wires.contains w || D.wires.contains (w.2, w.1)) &&
    D.wires.all (fun w => X.wires.contains w || X.wires.contains (w.2, w.1)) &&
    decide (X.wires.length = D.wires.length) && decide (X.boxes = D.boxes) &&
    decide (X.boxes ≠ []) && (idxs X.nodes).all (dl.contains ·) && decide (Facing D) &&
    decide (D.outs.map D.legChain = cl)

theorem sideSB_of {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {E : Env} {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool}
    {sc : List Ex} {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hW : WF D) (ht : t = String.ofList l) (hr : readC cs l = some S) (ho : OwnS S false g sc ec)
    (hX : S.dia = subD E.dimv E.mult X₀) (hl : S.boxes ≠ [] → S.flat = some (S.dia.expandK id))
    (hc : chkSB K dl cl X₀ D = true)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN E.mult cl) t E
      (totL sc ec) (D.expandK E.mult) := by
  subst ht
  simp only [chkSB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, rfl⟩ := hc
  have hn := nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h9 i hi)
  have R : Rel S.env E S.dia (numb E.mult D) := by
    rw [hX]
    exact ⟨hn, h2, h3, h4, h5, h6, by simp only [subD, numb, h7]⟩
  have hd' : ∀ w ∈ S.dia.wires, S.dia.portDim w.1 = S.dia.portDim w.2 :=
    List.map_inj_left.1 ho.typed
  have hN := WF_numb E.mult D hW
  obtain ⟨hb, he⟩ := expandK_rel R hW hd' rfl
  have hbx : S.boxes ≠ [] := by
    have : S.boxes = X₀.boxes.map (nb E.mult) := congrArg Diagram.boxes hX
    rw [this]
    simpa using h8
  refine ⟨S, _, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, ho.mixed,
    hl hbx,
    placed_of (Diagram.good_expandK (Rel.wf R hN hd') id), ?_, hb, ho.upt, he⟩
  rw [outs_expandK (Rel.wf R hN hd') ⟨by rw [R.outs]; exact h10.1, by rw [R.ins]; exact h10.2⟩]
  unfold outN
  have hc : ∀ p, S.dia.legChain p = (D.legChain p).map E.mult := fun p =>
    (Rel.legChain R hN p).trans (legChain_numb E.mult D p)
  rw [R.outs]
  show ((D.outs.map _).map _).sum = _
  simp only [List.map_map, Function.comp_def, hc, cidx_map]

/-- `sideSB_of` for a text without links. -/
theorem sideSB_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {E : Env} {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool}
    {sc : List Ex} {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hW : WF D) (ht : t = String.ofList l) (hr : readC cs l = some S) (ho : OwnS S false g sc ec)
    (hX : S.dia = subD E.dimv E.mult X₀) (hl : S.links = [])
    (hc : chkSB K dl cl X₀ D = true)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN E.mult cl) t E
      (totL sc ec) (D.expandK E.mult) :=
  sideSB_of hv hW ht hr ho hX (fun hb => (if_neg hb).trans (if_pos hl)) hc hpos hK hD hC

/-- The environment of dimensions 1 without phases, and one that reads a dimension as itself. -/
noncomputable def E1 (f : ℕ → ℕ) : Env := ⟨f, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩

/-- The diagram of a text by indices against `D`, without boxes. -/
noncomputable def chkSP (T : Tab) (K : List PhI) (dl : List ℕ) (X D : Diagram) : Bool :=
  andK (chk T (fun _ => 1) (fun _ _ _ _ => true) (subD (fun _ => 1) id X) D)
    (nodesI T.ν K X.nodes D.nodes && decide (X.boxes = []) && (idxs X.nodes).all (dl.contains ·))

theorem sideSP_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D D' : Diagram} {E : Env} {T : Tab} {K : List PhI} {dl : List ℕ} {m g : Bool}
    {sc : List Ex} {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hw : Wired D) (hdim : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2) (hD' : D' = D)
    (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S m g sc ec) (hX : (S.up m).dia = subD E.dimv E.mult X₀)
    (hc : chkSP T K dl X₀ D = true)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs m g D.outs.length t E
      (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) D' := by
  subst ht hD'
  simp only [chkSP, andK_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hc
  have hn := nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h3 i hi)
  have M0 := matches_of_chk' (E' := E1 id) (E := E1 fun _ => 1) hw rfl (fun _ _ => rfl)
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ h0
  have M : Matches S.env (S.up m).dia E D' T.ν T.π T.s := by
    rw [hX]
    exact ⟨M0.wired, M0.inj, hn, M0.outs, M0.ins, M0.len, M0.lt, M0.pinj, M0.wire⟩
  have hbx : (S.up m).boxes = [] := by
    have : (S.up m).boxes = X₀.boxes.map (nb E.mult) := congrArg Diagram.boxes hX
    rw [this, h2]; rfl
  refine ⟨S, (S.up m).dia, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, ho.mixed,
    (by cases m; exacts [if_pos hbx, if_pos hbx]), M.placed, by rw [M.outs, List.length_map], ?_, ho.upt,
    fun σ _ => M.eval hdim σ⟩
  unfold Diagram.bdims
  rw [M.bnd, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left fun p hp => M.portDim (List.mem_append_left _ hp)

theorem wired_of_fit {T : Tab} {K : List PhI} {dl : List ℕ} {X D : Diagram} {L : List (ℕ × ℕ)}
    {off : ℕ} (hc : D.check L off = true) (h : chkSP T K dl X D = true) : Wired D := by
  simp only [chkSP, andK_eq, Bool.and_eq_true] at h
  exact (matches_of_chk (E' := E1 id) (E := E1 fun _ => 1) hc rfl (fun _ _ => rfl)
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ h.1).wired

theorem dims_of_check {D : Diagram} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true) :
    ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2 := fun w hw => by
  simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.2 w hw

/-- Proves that dimensions are positive from the hypotheses. -/
macro "text_dims" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨?_, ?_⟩)
  all_goals
    repeat' first
      | assumption
      | exact Nat.succ_pos _
      | apply Nat.pow_pos
      | apply Nat.mul_pos))

/-! ## Phases of rules -/

theorem phaseAt_nil (k : ℕ) : phaseAt [] k = 0 := by simp [phaseAt, at_]

theorem phaseAt_rule (c s n : ℕ) (e : Ex) (k : ℕ) (hs : s ≠ 0) :
    phaseAt [(.w c s n, e)] k = (e.val fun x => if x = c then k else 0).re := by
  simp [phaseAt, at_, List.find?, isAt, hs]

theorem phaseAt_level (c n : ℕ) (e : Ex) (es : List (Tok × Ex)) (k : ℕ) :
    phaseAt ((.w c 0 n, e) :: es) k =
      if n = k then (e.val fun x => if x = c then k else 0).re else phaseAt es k := by
  by_cases h : n = k <;> simp [phaseAt, at_, List.find?, isAt, h]

/-- The number that sums and products of numbers make. -/
def Ex.nt : Ex → Option ℕ
  | num n => some n
  | add a b => a.nt.bind fun x => b.nt.map (x + ·)
  | mul a b => a.nt.bind fun x => b.nt.map (x * ·)
  | _ => none

theorem Ex.val_nt (ρ : ℕ → ℂ) : ∀ (e : Ex) {m : ℕ}, e.nt = some m → e.val ρ = m
  | num n, m, h => by
    simp only [Ex.nt, Option.some.injEq] at h
    simp only [Ex.val, h]
  | add a b, m, h => by
    simp only [Ex.nt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [Ex.val, a.val_nt ρ hx, b.val_nt ρ hy, Nat.cast_add]
  | mul a b, m, h => by
    simp only [Ex.nt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [Ex.val, a.val_nt ρ hx, b.val_nt ρ hy, Nat.cast_mul]

/-- The real value of an expression without roots, `pi`, `I`. -/
noncomputable def Ex.rl (ρ : ℕ → ℝ) : Ex → ℝ
  | num n => n
  | var c => ρ c
  | neg a => -a.rl ρ
  | add a b => a.rl ρ + b.rl ρ
  | sub a b => a.rl ρ - b.rl ρ
  | mul a b => a.rl ρ * b.rl ρ
  | div a b => a.rl ρ / b.rl ρ
  | pow a b => a.rl ρ ^ b.nt.getD 0
  | _ => 0

/-- Whether `rl` is the value. -/
def Ex.isRl : Ex → Bool
  | num _ => true
  | var c => c != code ['p', 'i'] && c != code ['I']
  | neg a => a.isRl
  | add a b | sub a b | mul a b | div a b => a.isRl && b.isRl
  | pow a b => a.isRl && b.nt.isSome
  | _ => false

theorem Ex.val_rl (ρ : ℕ → ℝ) : ∀ e : Ex, e.isRl = true → e.val (fun x => (ρ x : ℂ)) = (e.rl ρ : ℂ)
  | num n, _ => by simp [Ex.val, Ex.rl]
  | var c, h => by
    simp only [Ex.isRl, Bool.and_eq_true, bne_iff_ne] at h
    simp only [Ex.val, Ex.rl, if_neg h.1, if_neg h.2]
  | neg a, h => by simp only [Ex.val, Ex.rl, a.val_rl ρ h, Complex.ofReal_neg]
  | add a b, h => by
    simp only [Ex.isRl, Bool.and_eq_true] at h
    simp only [Ex.val, Ex.rl, a.val_rl ρ h.1, b.val_rl ρ h.2, Complex.ofReal_add]
  | sub a b, h => by
    simp only [Ex.isRl, Bool.and_eq_true] at h
    simp only [Ex.val, Ex.rl, a.val_rl ρ h.1, b.val_rl ρ h.2, Complex.ofReal_sub]
  | mul a b, h => by
    simp only [Ex.isRl, Bool.and_eq_true] at h
    simp only [Ex.val, Ex.rl, a.val_rl ρ h.1, b.val_rl ρ h.2, Complex.ofReal_mul]
  | div a b, h => by
    simp only [Ex.isRl, Bool.and_eq_true] at h
    simp only [Ex.val, Ex.rl, a.val_rl ρ h.1, b.val_rl ρ h.2, Complex.ofReal_div]
  | pow a b, h => by
    simp only [Ex.isRl, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨h, m, hm⟩ := h
    simp only [Ex.val, Ex.rl, a.val_rl ρ h, b.val_nt _ hm, hm, Option.getD_some,
      Complex.cpow_natCast, Complex.ofReal_pow]

theorem Ex.re_rl {e : Ex} (h : e.isRl = true) (c k : ℕ) :
    (e.val fun x => if x = c then k else 0).re = e.rl fun x => if x = c then k else 0 := by
  have : (fun x : ℕ => if x = c then (k : ℂ) else 0) =
      fun x => ((if x = c then (k : ℝ) else 0 : ℝ) : ℂ) := by
    funext x; split_ifs <;> simp
  rw [this, e.val_rl _ h, Complex.ofReal_re]

theorem ex_int {t q : ℝ} (z : ℤ) (h : t = q + z) : ex t = ex q := by
  rw [h, ex, ex, show 2 * (Real.pi : ℂ) * Complex.I * ((q + z : ℝ) : ℂ) =
    2 * Real.pi * Complex.I * q + z * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem back_mod {D k : ℕ} (h0 : 0 < k) (hk : k < D) : (((D - k) % D : ℕ) : ℝ) = D - k := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub hk.le]

theorem back_zero (D : ℕ) : (D - 0) % D = 0 := by simp

/-- Two phases that agree up to whole turns. -/
macro "turns" : tactic => `(tactic| (
  first
    | rfl
    | (refine congrArg ex ?_; first
        | (push_cast; ring1)
        | (push_cast; field_simp; done)
        | (push_cast; field_simp; ring1)
        | (push_cast; simp only [pow_add, pow_mul, pow_one, one_mul]; field_simp; done)
        | (push_cast; simp only [pow_add, pow_mul, pow_one, one_mul]; field_simp; ring1)
        | (push_cast; ring_nf; done)
        | (push_cast; ring_nf; field_simp; done)
        | (push_cast; ring_nf; field_simp; ring1))
    | (refine ex_int 1 ?_; push_cast; field_simp; try ring_nf; done)
    | (refine ex_int (-1) ?_; push_cast; field_simp; try ring_nf; done)))

/-- Proves the phase classes of a text with open names, `ls` unfolding the diagram's phases. -/
macro "text_rules " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨?_, ?_⟩)
  all_goals
    intro k hk
    try simp only [$ls,*] at hk ⊢
    all_goals
      have hR : (0 : ℝ) < k ∨ k = 0 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact .inr h
        · exact .inl (by exact_mod_cast h)
    all_goals try simp only [phv, phaseAt_nil, neg_zero, Nat.reduceMod, Nat.reduceDiv, if_true, if_false,
      reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
    all_goals first
      | rfl
      | (rcases hR with h0 | h0
         · have h0' : 0 < k := by exact_mod_cast h0
           try simp only [phaseAt_level, phaseAt_nil]
           try rw [phaseAt_rule _ _ _ _ _ (by decide), Ex.re_rl (by rfl)]
           simp only [Ex.rl, Ex.nt, Option.bind_some, Option.map_some, Option.getD_some, if_true,
             if_neg h0'.ne', back_mod h0' hk]
           turns
         · subst h0
           try simp only [phaseAt_level, phaseAt_nil, back_zero]
           try rw [phaseAt_rule _ _ _ _ _ (by decide), Ex.re_rl (by rfl)]
           simp [Ex.rl, Ex.nt])
      | (try simp only [phaseAt_level, phaseAt_nil]
         repeat rw [Ex.re_rl (by rfl)]
         simp only [Ex.rl, Ex.nt, Option.bind_some, Option.map_some, Option.getD_some]
         split_ifs <;> first
           | rfl
           | (exfalso; omega)
           | (refine congrArg ex ?_; push_cast; ring))))

/-! ## Scalars -/

/-- `z` is the positive number with the logarithm `r`. -/
def Lc (z : ℂ) (r : ℝ) : Prop := z = Complex.exp (r : ℂ)

theorem Lc.cast {d : ℕ} (h : 0 < d) : Lc (d : ℂ) (Real.log d) := by
  rw [Lc, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast h), Complex.ofReal_natCast]

theorem Lc.lit (n : ℕ) [n.AtLeastTwo] : Lc (ofNat(n) : ℂ) (Real.log n) :=
  Lc.cast (Nat.pos_of_ne_zero (NeZero.ne n))

theorem Lc.one : Lc 1 0 := by simp [Lc]

theorem Lc.mul {z w : ℂ} {a b : ℝ} (hz : Lc z a) (hw : Lc w b) : Lc (z * w) (a + b) := by
  rw [Lc, hz, hw, Complex.ofReal_add, Complex.exp_add]

theorem Lc.div {z w : ℂ} {a b : ℝ} (hz : Lc z a) (hw : Lc w b) : Lc (z / w) (a - b) := by
  rw [Lc, hz, hw, Complex.ofReal_sub, Complex.exp_sub]

theorem Lc.inv {z : ℂ} {a : ℝ} (hz : Lc z a) : Lc z⁻¹ (-a) := by
  rw [Lc, hz, Complex.ofReal_neg, Complex.exp_neg]

theorem Lc.pow {z : ℂ} {a : ℝ} (hz : Lc z a) (n : ℕ) : Lc (z ^ n) (n * a) := by
  rw [Lc, hz, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.exp_nat_mul]

theorem Lc.castMul {a b : ℕ} {x y : ℝ} (ha : Lc (a : ℂ) x) (hb : Lc (b : ℂ) y) :
    Lc ((a * b : ℕ) : ℂ) (x + y) := by
  rw [Nat.cast_mul]; exact ha.mul hb

theorem Lc.castPow {a : ℕ} {x : ℝ} (ha : Lc (a : ℂ) x) (n : ℕ) : Lc ((a ^ n : ℕ) : ℂ) (n * x) := by
  rw [Nat.cast_pow]; exact ha.pow n

theorem Lc.root {d : ℕ} {r : ℝ} (h : Lc (d : ℂ) r) : Lc (rt d) (1 / 2 * r) := by
  have h' : (d : ℝ) = Real.exp r := by
    have := h.trans (Complex.ofReal_exp r).symm
    exact_mod_cast this
  show ((Real.sqrt d : ℝ) : ℂ) = _
  rw [h', ← Complex.ofReal_exp, Real.sqrt_eq_rpow, ← Real.exp_mul, mul_comm]

theorem Lc.exp {z : ℂ} {r : ℝ} (h : Lc z r) : z = Complex.exp (r : ℂ) := h

theorem cpow_exp {z : ℂ} {r : ℝ} (h : Lc z r) (x : ℂ) : z ^ x = Complex.exp (x * (r : ℂ)) := by
  have h0 : z ≠ 0 := by rw [h]; exact Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero h0, h, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos r).le,
    Real.log_exp, mul_comm]

theorem Lc.half {z : ℂ} {r : ℝ} (h : Lc z r) : Lc (z ^ (1 / 2 : ℂ)) (1 / 2 * r) := by
  refine (cpow_exp h _).trans ?_
  push_cast; rfl

theorem Lc.half' {z : ℂ} {r : ℝ} (h : Lc z r) : Lc (z ^ (1 / ((2 : ℕ) : ℂ))) (1 / 2 * r) := h.half

/-- Proves `Lc` of a product of powers of names and numbers. -/
macro "log_of" : tactic => `(tactic| (
  repeat' first
    | (with_reducible apply Lc.cast; assumption)
    | with_reducible exact Lc.one
    | with_reducible exact Lc.lit _
    | (with_reducible apply Lc.cast; norm_num; done)
    | with_reducible apply Lc.root
    | with_reducible apply Lc.half
    | with_reducible apply Lc.half'
    | with_reducible apply Lc.castMul
    | with_reducible apply Lc.castPow
    | with_reducible apply Lc.mul
    | with_reducible apply Lc.div
    | with_reducible apply Lc.inv
    | with_reducible apply Lc.pow))

theorem om_exp (d : ℕ) : om d = Complex.exp (2 * Real.pi * Complex.I * (1 / d)) := by
  rw [om]; congr 1; ring

theorem mul_eq_exp {z w a b : ℂ} (hz : z = Complex.exp a) (hw : w = Complex.exp b) :
    z * w = Complex.exp (a + b) := by rw [hz, hw, Complex.exp_add]

theorem div_eq_exp {z w a b : ℂ} (hz : z = Complex.exp a) (hw : w = Complex.exp b) :
    z / w = Complex.exp (a - b) := by rw [hz, hw, Complex.exp_sub]

theorem inv_eq_exp {z a : ℂ} (hz : z = Complex.exp a) : z⁻¹ = Complex.exp (-a) := by
  rw [hz, Complex.exp_neg]

theorem pow_eq_exp {z a : ℂ} (hz : z = Complex.exp a) (n : ℕ) :
    z ^ n = Complex.exp (n * a) := by rw [hz, Complex.exp_nat_mul]

theorem neg_eq_exp {z a : ℂ} (hz : z = Complex.exp a) : -z = Complex.exp (a + Real.pi * Complex.I) := by
  rw [hz, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem I_exp : Complex.I = Complex.exp (Real.pi / 2 * Complex.I) := Complex.exp_pi_div_two_mul_I.symm

theorem conj_eq_exp {z a : ℂ} (hz : z = Complex.exp a) :
    (starRingEnd ℂ) z = Complex.exp ((starRingEnd ℂ) a) := by rw [hz, Complex.exp_conj]

theorem eq_of_exp {z w a b : ℂ} (hz : z = Complex.exp a) (hw : w = Complex.exp b) (h : a = b) :
    z = w := by rw [hz, hw, h]

/-- Two exponentials `m` turns apart. -/
theorem eq_of_exp_turn (m : ℤ) {z w a b : ℂ} (hz : z = Complex.exp a) (hw : w = Complex.exp b)
    (h : a = b + m * (2 * Real.pi * Complex.I)) : z = w := by
  rw [hz, hw, h]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨m, rfl⟩

/-- Closes `z ≠ 0` for a name or a sum of names, by the hypotheses on the names. -/
macro "no_zero" : tactic => `(tactic| first | assumption | (norm_cast; omega))

/-- `scal_by` for the exponents as they stand. -/
macro "scal_exp " eq:term:max : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg, Ex.val_add,
    Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil,
    mul_one, one_mul, Nat.cast_one, Complex.cpow_one, Complex.cpow_natCast]
  all_goals first
    | done
    | with_reducible rfl
    | (apply ($eq)
       iterate 2
         on_goal 1 =>
           repeat' first
             | with_reducible exact rfl
             | with_reducible exact Complex.exp_zero.symm
             | with_reducible exact I_exp
             | with_reducible exact om_exp _
             | (with_reducible apply Lc.exp; with_reducible apply Lc.cast; assumption)
             | with_reducible exact Lc.exp (Lc.lit _)
             | (with_reducible apply Lc.exp; with_reducible apply Lc.cast; norm_num; done)
             | (with_reducible apply Lc.exp; with_reducible apply Lc.root; log_of; done)
             | (with_reducible apply Lc.exp; with_reducible apply Lc.castMul; log_of; done)
             | (with_reducible apply Lc.exp; with_reducible apply Lc.castPow; log_of; done)
             | (with_reducible apply cpow_exp; log_of; done)
             | with_reducible apply neg_eq_exp
             | with_reducible apply conj_eq_exp
             | with_reducible apply inv_eq_exp
             | with_reducible apply pow_eq_exp
             | with_reducible apply mul_eq_exp
             | with_reducible apply div_eq_exp
       all_goals try simp only [map_mul, map_div₀, map_neg, map_zero, map_one, map_add, map_sub,
         map_natCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
       all_goals try push_cast
       all_goals first
         | ring1
         | (field_simp (disch := no_zero) <;> ring1))))

/-- Closes the reading of a scalar that is a product of powers of `d` and roots of one, by its
exponents, which `eq` compares; `h : 0 < d`. The second attempt reads a product of counts as one
natural number. -/
macro "scal_by " eq:term:max : tactic => `(tactic| first
  | scal_exp $eq
  | (simp only [totL, Ex.val_num, Ex.val_pi, Ex.val_I, Ex.val_sqrt, Ex.val_exp, Ex.val_neg,
       Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_div, Ex.val_pow, List.map, List.prod_cons,
       List.prod_nil, ← Nat.cast_mul]
     scal_exp $eq))

/-- `scal_by` for equal exponents. -/
macro "scal_at" : tactic => `(tactic| scal_by eq_of_exp)

theorem half_neg (n : ℕ) : (n : ℂ) ^ (-1 / 2 : ℂ) = (rt n)⁻¹ := by
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, Complex.cpow_neg, half_one]

/-- Closes the reading of a scalar that is a sum, as an equation of a ring. -/
macro "scal_ring" : tactic => `(tactic| (
  simp only [totL, Ex.val_num, Ex.val_sqrt, Ex.val_neg, Ex.val_add, Ex.val_sub, Ex.val_mul,
    Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil, mul_one, one_mul, Nat.cast_one,
    Nat.cast_ofNat, half_one, half_neg, Complex.cpow_ofNat, Complex.cpow_one, Complex.cpow_natCast]
  try push_cast
  try ring1))

theorem cpow_half_pow (x : ℂ) {k : ℕ} (_h : 2 ≤ k) :
    (x ^ (1 / 2 : ℂ)) ^ k = x ^ (k / 2) * (x ^ (1 / 2 : ℂ)) ^ (k % 2) := by
  have h2 : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    have := Complex.cpow_nat_inv_pow x (n := 2) two_ne_zero
    simpa using this
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, h2]

/-- Closes the reading of a scalar with square roots of sums, each root as one atom whose square is
the sum. -/
macro "scal_root" : tactic => `(tactic| (
  try simp only [totL, Ex.val_num, Ex.val_sqrt, Ex.val_neg, Ex.val_add, Ex.val_sub, Ex.val_mul,
    Ex.val_div, Ex.val_pow, List.map, List.prod_cons, List.prod_nil, mul_one, one_mul, Nat.cast_one,
    Nat.cast_ofNat, ← half_one, Complex.cpow_ofNat, Complex.cpow_one, Complex.cpow_natCast]
  try push_cast
  try ring_nf
  all_goals
    try simp (discharger := norm_num) only [cpow_half_pow, Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one]
    ring1))

/-! ## The terms -/

deriving instance Lean.ToExpr for Diagram

open Lean Elab Term Meta

/-- A name `n` of the text with its variable `u_n` and the number that stands for it while the
text is read. -/
structure Name where
  text : String
  var : Expr
  num : ℕ

/-- The value of `e` with the variables at their numbers. -/
def valAt (ns : Array Name) (e : Expr) : TermElabM ℕ := do
  let e := (← instantiateMVars e).replaceFVars (ns.map (·.var)) (ns.map fun n => mkRawNatLit n.num)
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => return n
  | .ok (.const ``Nat.zero _) => return 0
  | .ok r => match r.nat? with
    | some n => return n
    | none => throwError "no value: {r}"
  | .error _ => throwError "no value"

/-- The term for `v`: one of `tab`, else itself. -/
def termOf (tab : List (ℕ × Expr)) (v : ℕ) : Expr := (tab.lookup v).getD (mkNatLit v)

def exTerm (nt : List (ℕ × Expr)) : Ex → Expr
  | .num n => mkApp (.const ``Ex.num []) (termOf nt n)
  | .var c => toExpr (Ex.var c)
  | .neg a => mkApp (.const ``Ex.neg []) (exTerm nt a)
  | .call f a => mkApp2 (.const ``Ex.call []) (mkNatLit f) (exTerm nt a)
  | .add a b => mkApp2 (.const ``Ex.add []) (exTerm nt a) (exTerm nt b)
  | .sub a b => mkApp2 (.const ``Ex.sub []) (exTerm nt a) (exTerm nt b)
  | .mul a b => mkApp2 (.const ``Ex.mul []) (exTerm nt a) (exTerm nt b)
  | .div a b => mkApp2 (.const ``Ex.div []) (exTerm nt a) (exTerm nt b)
  | .pow a b => mkApp2 (.const ``Ex.pow []) (exTerm nt a) (exTerm nt b)

/-- `e`, a size of the text, as a term over the names. -/
def sizeTerm (nt : List (ℕ × Expr)) : Ex → MetaM Expr
  | .num n => return mkNatLit n
  | .var c => match nt.lookup c with
    | some x => return x
    | none => throwError "no value of a name in a size"
  | .add a b => do mkAppM ``HAdd.hAdd #[← sizeTerm nt a, ← sizeTerm nt b]
  | .sub a b => do mkAppM ``HSub.hSub #[← sizeTerm nt a, ← sizeTerm nt b]
  | .mul a b => do mkAppM ``HMul.hMul #[← sizeTerm nt a, ← sizeTerm nt b]
  | .pow a b => do mkAppM ``HPow.hPow #[← sizeTerm nt a, ← sizeTerm nt b]
  | _ => throwError "no size"

/-- The dimensions written in the generators of a line, in order. -/
partial def genSizes (ps : List (ℕ × ℕ)) : List Tok → List (List Ex)
  | .w k _ _ :: .p 40 :: r =>
    let kinds := [['Z'], ['X'], ['W'], ['G'], ['F'], ['T'], ['T', 'i'], ['B'], ['S']].map code
    let args := match r with
      | .w _ 0 _ :: .p 45 :: .p 62 :: .w _ 0 _ :: .p 44 :: r => r
      | r => r
    if kinds.contains k then match wholeE [] false ps args with
      | some ((a, _), .p 44 :: r') => match wholeE [] false ps r' with
        | some ((b, _), _) => [a, b] :: genSizes ps r
        | none => [a] :: genSizes ps r
      | some ((a, _), _) => [a] :: genSizes ps r
      | none => genSizes ps r
    else genSizes ps r
  | _ :: r => genSizes ps r
  | [] => []

/-- The count written in a `repeat` line. -/
def repSize (ps : List (ℕ × ℕ)) : List Tok → Option Ex
  | .w c _ _ :: r => if c = code ['r', 'e', 'p', 'e', 'a', 't'] then
      (wholeE [] true ps r).map (·.1.1) else none
  | _ => none

syntax symName := ident " := " num

/-- The part `what` of the reading of the text `t` at open names, against the diagram `d` over `E`;
`m`: the text's diagram (`false`), its doubled one (`true`) or the one with its discards open (`opened`). -/
elab "sym% " what:ident t:ident m:ident d:ident e:term:max " [" ns:symName,* "]" : term => do
  let ns ← ns.getElems.mapM fun n => match n with
    | `(symName| $x:ident := $k:num) => do
      return (⟨x.getId.toString.drop 2 |>.toString, ← elabTerm x none, k.getNat⟩ : Name)
    | _ => throwUnsupportedSyntax
  let some S := readAt (ns.toList.map fun n => (n.text, n.num)) (← strOf t)
    | throwError "the text {t} is not read"
  let D ← diaOf d
  let X := if m.getId == `opened then S.opened else (S.up (m.getId == `true)).dia
  let nt : List (ℕ × Expr) := ns.toList.map fun n => (n.num, n.var)
  let ex := exTerm nt
  let nat := Lean.mkConst ``Nat
  let pairTy (a b : Expr) := mkApp2 (.const ``Prod [0, 0]) a b
  let pair (ta tb a b : Expr) := mkApp4 (.const ``Prod.mk [0, 0]) ta tb a b
  let list (ty : Expr) (l : List Expr) : Expr :=
    l.foldr (fun a r => mkApp3 (.const ``List.cons [0]) ty a r) (mkApp (.const ``List.nil [0]) ty)
  let exT := Lean.mkConst ``Ex
  let entT := pairTy (.const ``Tok []) exT
  let entries (es : List (Tok × Ex)) := list entT (es.map fun a => pair (.const ``Tok []) exT (toExpr a.1) (ex a.2))
  let E ← elabTermEnsuringType e (Lean.mkConst ``Env)
  synthesizeSyntheticMVarsNoPostponing
  let E ← instantiateMVars E
  let dimT (i : ℕ) := mkApp2 (.const ``Env.dimv []) E (mkNatLit i)
  let mulT (i : ℕ) := mkApp2 (.const ``Env.mult []) E (mkNatLit i)
  let table (l : List ℕ) (f : ℕ → Expr) : TermElabM (List (ℕ × Expr)) :=
    l.eraseDups.mapM fun i => do return (← valAt ns (f i), f i)
  let N := X.nodes.zipWith (fun a b => (⟨a.id, a.kind, b.dim,
    if a.kind = .B ∨ a.kind = .S then b.ph else a.ph, b.outs, b.ins⟩ : DNode)) D.nodes
  let B := X.boxes.zipWith (fun a b => (⟨a.id, b.mult, a.parent, a.nodes, a.ports⟩ : DBox)) D.boxes
  let X₀ : Diagram := ⟨N, X.wires, X.outs, X.ins, B⟩
  let K : List PhI := ((X.nodes.zip D.nodes).filterMap fun q => match q.2.kind with
    | .Z | .X => some (false, q.2.dim, q.1.ph, q.2.ph)
    | .ZW => some (true, q.2.dim, q.1.ph, q.2.ph)
    | _ => none).eraseDups
  match what.getId with
  | `dia => return toExpr X₀
  | `pairs => return toExpr K
  | `dims => return toExpr (idxs X₀.nodes).eraseDups
  | `tab => return toExpr (mkTab X D)
  | `outs => return toExpr (D.outs.map D.legChain)
  | `scalars => return list exT (S.scalar.map ex)
  | `copies =>
    let mt ← table (D.boxes.map (·.mult)) mulT
    return list (pairTy exT nat) (S.eachC.map fun q => pair exT nat (ex q.1) (termOf mt q.2))
  | `classes =>
    let rest := pairTy nat (pairTy nat nat)
    return list (pairTy (.const ``Bool []) (pairTy (mkApp (.const ``List [0]) entT) rest))
      (K.map fun p => let c := PhI.cls S p
        pair (.const ``Bool []) (pairTy (mkApp (.const ``List [0]) entT) rest) (toExpr c.1)
          (pair (mkApp (.const ``List [0]) entT) rest (entries c.2.1) (toExpr c.2.2)))
  | `src =>
    let dt ← table (idxs D.nodes) dimT
    let mt ← table (D.boxes.map (·.mult)) mulT
    let dims (l : List ℕ) := list nat (l.map (termOf dt))
    let nodes := S.nodes.map fun n => mkAppN (.const ``DNode.mk []) #[mkNatLit n.id, toExpr n.kind,
      termOf dt n.dim, if n.kind = .B ∨ n.kind = .S then termOf dt n.ph else mkNatLit n.ph,
      dims n.outs, dims n.ins]
    let phT := pairTy nat (mkApp (.const ``List [0]) entT)
    let phases := S.phases.map fun q =>
      pair nat (mkApp (.const ``List [0]) entT) (mkNatLit q.1) (entries q.2)
    let boxes := S.boxes.map fun b => mkAppN (.const ``DBox.mk []) #[mkNatLit b.id, termOf mt b.mult,
      toExpr b.parent, toExpr b.nodes, toExpr b.ports]
    return mkAppN (.const ``Src.mk []) #[list (.const ``DNode []) nodes, list phT phases,
      toExpr S.wires, toExpr S.outs, toExpr S.ins, list exT (S.scalar.map ex), toExpr S.io,
      list (.const ``DBox []) boxes, toExpr S.links,
      list (pairTy nat exT) (S.each.map fun q => pair nat exT (mkNatLit q.1) (ex q.2)),
      list (pairTy nat nat) (S.dims.map fun q => pair nat nat (mkNatLit q.1) (termOf (dt ++ nt) q.2)),
      toExpr S.loops]
  | `text =>
    let ls := lines (lex (← strOf t).toList 0 0 0)
    let own := ls.flatMap param
    let ps := ns.toList.map (fun n => (code n.text.toList, n.num)) ++ own
    let vt := ns.toList.map (fun n => (code n.text.toList, n.var)) ++
      own.map fun q => (q.1, mkNatLit q.2)
    let gs := ls.flatMap (genSizes ps)
    let rs := ls.filterMap (repSize ps)
    unless gs.length = S.nodes.length ∧ rs.length = S.boxes.length do
      throwError "the sizes of the text {t} are not told apart"
    let gt ← gs.mapM fun g => g.mapM fun e => do return ← sizeTerm vt e
    let nodes ← (S.nodes.zip gt).mapM fun (n, g) => do
      let some a := g[0]? | throwError "no size"
      let b := g[1]?.getD a
      let both ← mkAppM ``HMul.hMul #[a, b]
      let outs := if n.kind = .B then [both] else if n.kind = .S then [a, b] else n.outs.map fun _ => a
      let ins := if n.kind = .B then [a, b] else if n.kind = .S then [both] else n.ins.map fun _ => a
      return mkAppN (.const ``DNode.mk []) #[mkNatLit n.id, toExpr n.kind, a,
        if n.kind = .B ∨ n.kind = .S then b else mkNatLit n.ph, list nat outs, list nat ins]
    let phT := pairTy nat (mkApp (.const ``List [0]) entT)
    let phases := S.phases.map fun q =>
      pair nat (mkApp (.const ``List [0]) entT) (mkNatLit q.1) (entries q.2)
    let boxes ← (S.boxes.zip rs).mapM fun (b, r) => do
      return mkAppN (.const ``DBox.mk []) #[mkNatLit b.id, ← sizeTerm vt r, toExpr b.parent,
        toExpr b.nodes, toExpr b.ports]
    let dims ← S.dims.mapM fun q => do
      let some g := (((S.nodes.zip gt).find? fun n =>
          (n.1.kind = .Z ∨ n.1.kind = .X ∨ n.1.kind = .ZW) ∧ n.1.ph = 4 * q.1).map (·.2)).bind (·[0]?)
        | throwError "no node with the phases {q.1}"
      return pair nat nat (mkNatLit q.1) g
    return mkAppN (.const ``Src.mk []) #[list (.const ``DNode []) nodes, list phT phases,
      toExpr S.wires, toExpr S.outs, toExpr S.ins, list exT (S.scalar.map ex), toExpr S.io,
      list (.const ``DBox []) boxes, toExpr S.links,
      list (pairTy nat exT) (S.each.map fun q => pair nat exT (mkNatLit q.1) (ex q.2)),
      list (pairTy nat nat) dims, toExpr S.loops]
  | w => throwError "no part {w}"

/-! ## The text's form of a size and the proof's -/

/-- `a` with a variable for each number where `b` is written in another way, and the pairs. -/
partial def sizePairs (a b : Expr) : StateT (Array (Expr × Expr × Expr)) MetaM Expr := do
  if a == b then return a
  let whole := (← inferType a).isConstOf ``Nat
  if whole then
    if let some q := (← get).find? fun q => q.1 == a && q.2.1 == b then return q.2.2
    let x := Expr.fvar (← mkFreshFVarId)
    modify (·.push (a, b, x))
    return x
  unless a.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do
    throwError "the two readings differ in more than their sizes"
  return mkAppN a.getAppFn (← (a.getAppArgs.zip b.getAppArgs).mapM fun q => sizePairs q.1 q.2)

/-- Reduces the equality of two readings to those of their sizes. -/
elab "size_pairs" : tactic => Tactic.liftMetaTactic fun g => do
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  let some a' ← delta? a | throwError "no reading"
  let some b' ← delta? b | throwError "no reading"
  let (body, qs) ← (sizePairs a'.headBeta b'.headBeta).run #[]
  let xs := qs.map (·.2.2)
  let mut f := body.abstract xs
  for _ in xs do f := .lam `s (Lean.mkConst ``Nat) f .default
  let mut h ← mkEqRefl f
  let mut gs := []
  for (x, y, _) in qs do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq x y)
    h ← mkCongr h m
    gs := gs ++ [m.mvarId!]
  g.assign h
  return gs

theorem split_mul {c a b : ℕ} (h : c = a * b) (x : ℕ) : c ^ x = a ^ x * b ^ x := by
  rw [h, mul_pow]

theorem split_pow {c p a : ℕ} (h : c = p ^ a) (x : ℕ) : c ^ x = p ^ (a * x) := by
  rw [h, pow_mul]

/-- `c ^ x` for a number `c` that is no prime as powers of its primes. -/
simproc_decl prime_base ((_ : ℕ) ^ (_ : ℕ)) := fun e => do
  let (``HPow.hPow, #[_, _, _, _, b, x]) := e.getAppFnArgs | return .continue
  let some c ← getNatValue? b | return .continue
  if c < 2 || (← getNatValue? x).isSome then return .continue
  let p := c.minFac
  let mut a := 0
  let mut r := c
  while r % p == 0 do
    a := a + 1
    r := r / p
  if a == 1 && r == 1 then return .continue
  let rflOf (t : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq b t)
  let pr ← if r == 1 then
      mkAppM ``split_pow #[← rflOf (← mkAppM ``HPow.hPow #[mkNatLit p, mkNatLit a]), x]
    else
      mkAppM ``split_mul #[← rflOf (← mkAppM ``HMul.hMul #[mkNatLit (p ^ a), mkNatLit r]), x]
  let some (_, _, t) := (← instantiateMVars (← inferType pr)).eq? | return .continue
  return .visit { expr := t, proof? := some pr }

/-- Puts a variable for `x + 1`, for each number `x` of the context. -/
elab "whole_names" : tactic => Tactic.withMainContext do
  let mut g ← Tactic.getMainGoal
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.isConstOf ``Nat then
      let e ← mkAppM ``HAdd.hAdd #[d.toExpr, mkNatLit 1]
      if (← kabstract (← instantiateMVars (← g.getType)) e).hasLooseBVars then
        g := (← g.generalize #[{ expr := e }]).2
  Tactic.replaceMainGoal [g]

/-- Closes an equation of sums of products of powers, by the powers of the primes. -/
macro "size_ring" : tactic => `(tactic| first
  | (whole_names; first
      | ring1
      | (simp only [prime_base, mul_pow, ← pow_mul] <;> ring1))
  | ring1
  | (simp only [prime_base, mul_pow, ← pow_mul] <;> ring1)
  | omega)

/-- The reading in the text's sizes is that in the proof's, `ls` unfolding the diagram's sizes. -/
macro "text_sizes " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  size_pairs
  all_goals first
    | with_reducible rfl
    | (simp only [$ls,*]; done)
    | (simp only [$ls,*]; size_ring)
    | size_ring
    | rfl
    | (simp [$ls,*]; done)
    | (simp [$ls,*]; size_ring)))

end ArchytasZX.Read
