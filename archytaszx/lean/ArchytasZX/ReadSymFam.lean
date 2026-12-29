/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadFold
import ArchytasZX.ReadSym

/-!
# A text with several chain boxes against a family diagram, at every count

`sideSF_ok`: the text, its boxes copied `k` times each, against `(F.famExpand k).thinAll xs`. `D` is the
text's diagram by indices as the engine has it, and `F` and `xs` its `famOf`.
-/

namespace ArchytasZX.Read

open Diagram DBridge

/-- Whether the copies of `X` are those of `famOf`: several boxes, or one with a leg per copy. -/
def famly (X : Diagram) (L : List (Port × Port)) : Bool :=
  decide (2 ≤ X.boxes.length) || match X.boxes with
    | [b] => X.legged L b.nodes
    | _ => false

theorem famly_sub {f g : ℕ → ℕ} {X : Diagram} {L : List (Port × Port)} (h : famly X L = true) :
    famly (subD f g X) L = true := by
  unfold famly at h ⊢
  rw [show (subD f g X).boxes = X.boxes.map (nb g) from rfl]
  match hx : X.boxes with
  | [] => rw [hx] at h; simp at h
  | [b] =>
    rw [hx] at h
    have h' : X.legged L b.nodes = true := by simpa using h
    simp only [List.map_cons, List.map_nil, Bool.or_eq_true]
    exact .inr h'
  | b :: c :: bs => simp

theorem flat_fam {S : Src} {k : ℕ} (h2 : famly S.dia (S.links.map (·.2)) = true) (hk : ∀ b ∈ S.boxes, b.mult = k)
    (hl : S.links ≠ []) (hlo : S.loops = []) : S.flat = some (((S.srt.famOf (S.links.map (·.2))).1.famExpand k).thinAll
      (S.srt.famOf (S.links.map (·.2))).2) := by
  unfold Src.flat
  have hd : S.dia.boxes = S.boxes := rfl
  unfold famly at h2
  rw [hd] at h2
  rw [if_neg (by intro h; simp [h] at h2), if_neg hl, if_neg (fun h => h hlo)]
  match hb : S.boxes, h2 with
  | [b], h2 =>
    have h0 : b.mult = k := hk b (by simp [hb])
    have h3 : S.dia.legged (S.links.map (·.2)) b.nodes = true := by simpa using h2
    simp only [h0, if_pos h3]
  | b :: c :: bs, _ =>
    have h0 : b.mult = k := hk b (by simp [hb])
    have : (c :: bs).all (fun a => Nat.beq a.mult k) = true :=
      List.all_eq_true.2 fun a ha => by
        rw [Nat.beq_eq]; exact hk a (hb ▸ List.mem_cons_of_mem _ ha)
    simp only [h0, if_pos this]

theorem head_dim {S : Src} {E : Env} {ns : List DNode} (hN : S.nodes = ns.map (subN E.dimv))
    (h : (ns.map (·.dim)).head? = some 0) : S.env.dimv 0 = E.dimv 0 := by
  show (S.nodes.map (·.dim)).headD 1 = _
  rw [hN]
  cases ns with
  | nil => simp at h
  | cons a as =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h
    simp only [List.map_cons, List.headD_cons, subN, h]

theorem zero_phase {S : Src} {E : Env} (h0 : ∀ j, E.phase 0 j = 0) (hz : S.phases.lookup 0 = none)
    (j : ℕ) : ex (S.env.phase 0 j) = ex (E.phase 0 j) := by
  rw [h0]
  congr 1
  show phaseAt ((S.phases.lookup 0).getD []) j = 0
  rw [hz]
  simp [phaseAt, at_]

/-- The closed conditions of `sideF_of`. -/
def chkSF (K : List PhI) (dl : List ℕ) (cl : List (List ℕ)) (X D : Diagram) (L : List (Port × Port))
    (F : FamDiagram) (xs : List ℕ) : Bool :=
  nodesI id K X.nodes D.nodes && decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
    decide (X.wires.insertionSort (wireLe · ·) = D.wires) &&
    decide (X.boxes.map noMult = D.boxes.map noMult) && decide (X.boxes ≠ []) &&
    decide (L ≠ []) && (idxs X.nodes).all (dl.contains ·) &&
    decide ((X.nodes.map (·.dim)).head? = some 0) &&
    decide ((D.famOf L).1.base = F.base) && decide ((D.famOf L).1.links = F.links) &&
    decide ((D.famOf L).2 = xs) && F.pairs.isEmpty && F.ph.isEmpty && F.dim.isEmpty &&
    F.legs.isEmpty && decide (Facing F.base) && decide (F.base.outs.map F.base.legChain = cl) &&
    decide (FamWired F) && decide F.FamFit && decide F.FamTyped && decide (F.ThinIds xs)

theorem sideF_of {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {F : FamDiagram} {xs : List ℕ} {L : List (Port × Port)} {k : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool} {sc : List Ex}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char} (hc : chkSF K dl cl X₀ D L F xs = true)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hfl : S.flat = some (((S.srt.famOf L).1.famExpand k).thinAll (S.srt.famOf L).2))
    (hz : S.phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN (fun _ => k) cl) t E (totL sc ec) ((F.famExpand k).thinAll xs) := by
  subst ht
  simp only [chkSF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, p1⟩, p2⟩,
    p3⟩, p4⟩, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hc
  have hn := nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h8 i hi)
  have hw : S.wires = X₀.wires := congrArg Diagram.wires hX
  have hN : S.nodes = X₀.nodes.map (subN E.dimv) := congrArg Diagram.nodes hX
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX
  have R : Sim S.env E S.srt D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show List.Forall₂ _ S.nodes _
      rw [hN]; exact hn
    · show S.wires.insertionSort _ = _
      rw [hw]; exact h4
    · exact (congrArg Diagram.outs hX).trans h2
    · exact (congrArg Diagram.ins hX).trans h3
  have hd0 := head_dim (E := E) hN h9
  have hph := zero_phase (E := E) h0 hz
  have hb : S.srt.boxes.map noMult = D.boxes.map noMult := by
    show S.boxes.map noMult = _
    rw [hB, List.map_map, ← h5]
    exact List.map_congr_left fun b _ => rfl
  obtain ⟨T, T1, T2⟩ := R.famOf hd0 hph hb L
  have T' : SimB S.env E (S.srt.famOf L).1.base F.base := by rw [← h10]; exact T
  have M : Sim S.env E (((S.srt.famOf L).1.famExpand k).thinAll (S.srt.famOf L).2)
      ((F.famExpand k).thinAll xs) := by
    rw [T2, h12]
    exact (T'.famExpand ⟨rfl, rfl, rfl, rfl⟩ ⟨p1, p2, p3, p4⟩ (T1.trans h11) k).thinAll xs
  have hG := (FamDiagram.fam_thin f4 f5 f6 E h0 k).good
  refine ⟨S, _, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, ho.mixed, hfl,
    placed_of (M.good hG), ?_, M.bdims hd0, ho.upt, fun σ _ => M.eval hd0 σ⟩
  rw [M.outs, outs_thinAll, famExpand_links ⟨p1, p2, p3, p4⟩]
  show (F.base.expandK fun _ => k).outs.length = _
  rw [outs_family f3 f4.2.1 f1, f2]

/-- Several boxes with open links. -/
theorem sideSF_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {F : FamDiagram} {xs : List ℕ} {L : List (Port × Port)} {k : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool} {sc : List Ex}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char} (hc : (chkSF K dl cl X₀ D L F xs && famly X₀ L) = true)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = L) (hlo : S.loops = []) (hz : S.phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN (fun _ => k) cl) t E (totL sc ec) ((F.famExpand k).thinAll xs) := by
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc, h2⟩ := hc
  have h7 : L ≠ [] := by
    simp only [chkSF, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX
  have hm : ∀ b ∈ S.boxes, b.mult = k := fun b hb => by
    rw [hB] at hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rfl
  have hfl := flat_fam (S := S) (k := k) (by rw [hX, hl]; exact famly_sub h2) hm
    (fun e => h7 (by rw [← hl, e]; rfl)) hlo
  rw [hl] at hfl
  exact sideF_of hv hc h0 ht hr ho hX hfl hz hpos hK hD hC

/-- The meaning of a text whose chains close to rings. -/
theorem flat_loop {S : Src} {k : ℕ} (h1 : S.boxes ≠ []) (hk : ∀ b ∈ S.boxes, b.mult = k)
    (hl : S.links ≠ []) (hlo : S.loops ≠ []) (hin : S.links.all (S.loops.contains ·.1) = true) :
    S.flat = if k = 0 then some (S.dia.expandK id) else
      some (((S.srt.famOf (S.links.map (·.2))).1.famExpand k).thinAll
        (S.srt.famOf (S.links.map (·.2))).2) := by
  unfold Src.flat
  rw [if_neg h1, if_neg hl, if_pos hlo]
  match hb : S.boxes, h1 with
  | b :: bs, _ =>
    have h0 : b.mult = k := hk b (by simp [hb])
    have h2 : (bs.all fun c => Nat.beq c.mult k) = true :=
      List.all_eq_true.2 fun a ha => by
        rw [Nat.beq_eq]; exact hk a (hb ▸ List.mem_cons_of_mem _ ha)
    simp only [h0, h2, hin, Bool.and_self, if_true]

/-- Rings of at least one copy. -/
theorem sideSL_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {F : FamDiagram} {xs : List ℕ} {L : List (Port × Port)} {k : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool} {sc : List Ex}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char} (hc : chkSF K dl cl X₀ D L F xs = true)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = L)
    (hlo : (decide (S.loops ≠ []) && S.links.all (S.loops.contains ·.1)) = true) (hk : 0 < k) (hz : S.phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN (fun _ => k) cl) t E (totL sc ec) ((F.famExpand k).thinAll xs) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
  have h7 : L ≠ [] := by
    simp only [chkSF, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX
  have hm : ∀ b ∈ S.boxes, b.mult = k := fun b hb => by
    rw [hB] at hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rfl
  have h6 : X₀.boxes ≠ [] := by
    simp only [chkSF, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hfl := flat_loop (S := S) (k := k) (by rw [hB]; simpa using h6) hm
    (fun e => h7 (by rw [← hl, e]; rfl)) hlo.1 hlo.2
  rw [hl, if_neg hk.ne'] at hfl
  exact sideF_of hv hc h0 ht hr ho hX hfl hz hpos hK hD hC

/-- A ring of no copies: the text without the ring, against the diagram `Z`. -/
theorem sideSZ_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D Z : Diagram} {E : Env} {K : List PhI} {dl : List ℕ} {cl : List (List ℕ)} {g : Bool}
    {sc : List Ex} {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hW : WF D) (hZ : D.expandK (fun _ => 0) = Z) (hm : E.mult = fun _ => 0)
    (ht : t = String.ofList l) (hr : readC cs l = some S) (ho : OwnS S false g sc ec)
    (hX : S.dia = subD E.dimv E.mult X₀) (hl : S.links ≠ [])
    (hlo : (decide (S.loops ≠ []) && S.links.all (S.loops.contains ·.1)) = true)
    (hc : chkSB K dl cl X₀ D = true)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g (outN E.mult cl) t E (totL sc ec) Z := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
  have hB : S.boxes = X₀.boxes.map (nb E.mult) := congrArg Diagram.boxes hX
  have h := sideSB_of hv hW ht hr ho hX (fun hb => (flat_loop hb (k := 0) (fun b h => by
    rw [hB, hm] at h
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
    rfl) hl hlo.1 hlo.2).trans (if_pos rfl)) hc hpos hK hD hC
  rw [hm, hZ] at h
  rw [hm]
  exact h

/-- The closed conditions of `sideSO_ok`. -/
def chkSO (K : List PhI) (dl : List ℕ) (X D : Diagram) (cD : DChain) : Bool :=
  nodesI id K X.nodes D.nodes && decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
    decide (X.wires.insertionSort (wireLe · ·) = D.wires) &&
    decide (X.boxes.map (·.nodes) = [cD.box.nodes]) &&
    decide (cD.links ≠ []) && (idxs X.nodes).all (dl.contains ·) &&
    decide ((X.nodes.map (·.dim)).head? = some 0) && decide (D.OpenFit cD) &&
    !D.legged cD.links cD.box.nodes

theorem sideSO_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {cD : DChain} {k : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {g : Bool} {sc : List Ex}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char} (hc : chkSO K dl X₀ D cD = true)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = cD.links) (hlo : S.loops = []) (hz : S.phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g D.outs.length t E (totL sc ec) (D.expandOpen cD k) := by
  subst ht
  simp only [chkSO, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩, hF⟩, hg⟩ := hc
  have hn := nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h8 i hi)
  have hw : S.wires = X₀.wires := congrArg Diagram.wires hX
  have hN : S.nodes = X₀.nodes.map (subN E.dimv) := congrArg Diagram.nodes hX
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX
  have R : Sim S.env E S.srt D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show List.Forall₂ _ S.nodes _
      rw [hN]; exact hn
    · show S.wires.insertionSort _ = _
      rw [hw]; exact h4
    · exact (congrArg Diagram.outs hX).trans h2
    · exact (congrArg Diagram.ins hX).trans h3
  have hd0 := head_dim (E := E) hN h9
  have hph := zero_phase (E := E) h0 hz
  obtain ⟨b, hb, e⟩ := List.map_eq_singleton_iff.1 h5
  rw [hb] at hB
  have M := R.expandOpen hd0 hph (c' := ⟨nb (fun _ => k) b, S.links.map (·.2)⟩) (c := cD) e hl k
  have hlk : S.links ≠ [] := fun e => h7 (by rw [← hl, e]; rfl)
  refine ⟨S, _, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, ho.mixed, ?_,
    placed_of (M.good (open_good hF k)), (congrArg List.length M.outs).trans (outs_expandOpen hF k),
    M.bdims hd0, ho.upt, fun σ _ => M.eval hd0 σ⟩
  show S.flat = _
  unfold Src.flat
  rw [if_neg (by rw [hB]; simp), if_neg hlk, if_neg (fun h => h hlo), hB]
  have hg' : S.dia.legged (S.links.map (·.2)) (nb (fun _ => k) b).nodes = false := by
    have ho : S.dia.bnd = D.bnd := by
      rw [hX]
      exact congrArg₂ (· ++ ·) h2 h3
    unfold Diagram.legged at hg ⊢
    rw [ho, hl, show (nb (fun _ => k) b).nodes = cD.box.nodes from e]
    simpa using hg
  show (if S.dia.legged _ _ = true then _ else _) = _
  rw [hg']
  rfl

/-- A side against a diagram that equals the first one. -/
theorem SideAt.along {vs : List (String × ℕ)} {m g : Bool} {o : ℕ} {t : String} {E : Env} {s : ℂ}
    {D D' : Diagram} (h : SideAt vs m g o t E s D) (e : DEqual E 1 D 1 D') : SideAt vs m g o t E s D' := by
  obtain ⟨S, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  refine ⟨S, x, a1, a2, a3, a4, a5, a6, a7, a8.trans (by rw [e.1]), a9, fun σ hσ => ?_⟩
  have hσ' : D.InRange E σ := by
    have hl := congrArg List.length e.1
    simp only [Diagram.bdims, List.length_map] at hl
    unfold Diagram.InRange at hσ ⊢
    rw [e.1, hl]; exact hσ
  have := e.2 σ hσ'
  rw [one_mul, one_mul] at this
  exact (a10 σ hσ').trans this

/-- The closed conditions of `OpenFam`. -/
def chkFold (X : Diagram) (c : DChain) (F : FamDiagram) (xs : List ℕ) : Bool :=
  let S := (X.hold c).split c [] F.base.boxes
  let B := (X.hold c).nodes
  decide (S.base = F.base) && decide (S.links = F.links) && F.pairs.isEmpty && F.ph.isEmpty &&
    F.dim.isEmpty && F.legs.isEmpty && decide F.FamFit && decide F.FamTyped && decide (FamWired F) &&
    decide (Facing F.base) && (B.all fun n => F.base.boxed n.id == decide (n.id ∈ c.box.nodes)) &&
    (B.all fun n => decide (n.kind ∈ ([.Z, .X, .ZW, .B, .S, .F, .T, .Ti, .W] : List Kind))) &&
    ((X.hold c).bnd.all fun p => (F.base.legChain p).isEmpty) &&
    decide (F.base.SL (fun _ => 0) = (List.range (X.hold c).bnd.length).map (·, [])) &&
    decide (X.OpenFit c) && decide (F.ThinIds xs)

theorem chkFold_ok {X : Diagram} {c : DChain} {F : FamDiagram} {xs : List ℕ}
    (h : chkFold X c F xs = true) : OpenFam X c F xs := by
  simp only [chkFold, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, f1⟩, f2⟩, f3⟩, f4⟩, g1⟩, g2⟩, g3⟩, g4⟩, o⟩, x⟩ := h
  refine ⟨o, ⟨?_, f1, f2, f3, f4, g1, g2, g3, g4⟩, x⟩
  rw [split_eq h1 h2]
  cases F
  simp_all

/-- `sideSO_ok` against the chain's family diagram `F` without its spiders `xs`. -/
theorem sideSX_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {cD : DChain} {F : FamDiagram} {xs : List ℕ} {k : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {g : Bool} {sc : List Ex}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hc : (chkSO K dl X₀ D cD && chkFold D cD F xs) = true)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = cD.links) (hlo : S.loops = []) (hz : S.phases.lookup 0 = none)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideAt vs false g D.outs.length t E (totL sc ec) ((F.famExpand k).thinAll xs) := by
  rw [Bool.and_eq_true] at hc
  exact (sideSO_ok hv hc.1 h0 ht hr ho hX hl hlo hz hpos hK hD hC).along (open_fam (chkFold_ok hc.2) h0 k)

end ArchytasZX.Read
