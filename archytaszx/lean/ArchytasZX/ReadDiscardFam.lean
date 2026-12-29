/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadDiscard
import ArchytasZX.ReadSymFam
import ArchytasZX.ReadTraceSum

/-!
# Texts with discards in a chain

`SameChain`: two texts are the same channel, in either of them discards in copies that are linked. The copies
of a text with links are those of `Src.flat`, its discards open; `Src.trace` sums the entry of these copies
times its conjugate over the discarded ends. `sideL_ok` is a side with links, `sideCh_side` one without,
and `sameChain_of` the step from the export's doubled diagrams.
-/

namespace ArchytasZX

open Diagram

/-- The value at position `p` of the copies of `D` is that of its boundary port in its copy. -/
def Diagram.named (D : Diagram) (ks : ℕ → ℕ) (v : ℕ → List ℕ → ℕ) (p : ℕ) : ℕ :=
  v ((D.SL ks).getD p (0, [])).1 ((D.SL ks).getD p (0, [])).2

/-- The dimension of the first `k` boundary ports and the counts of the boxes that copy them. -/
def Diagram.shapeTo (D : Diagram) (E : Env) (ks : ℕ → ℕ) (k : ℕ) : List (ℕ × List ℕ) :=
  (D.bnd.take k).map fun p => (E.dimv (D.portDim p), (D.legChain p).map ks)

/-- The values `u` fit the shape `sh`. -/
def FitsShape (sh : List (ℕ × List ℕ)) (u : ℕ → List ℕ → ℕ) : Prop :=
  ∀ i (hi : i < sh.length), ∀ t ∈ cidx id sh[i].2, u i t < sh[i].1

theorem fits_within {D : Diagram} {E : Env} {ks : ℕ → ℕ} {k : ℕ} {u : ℕ → List ℕ → ℕ}
    (h : FitsShape (D.shapeTo E ks k) u) : ∀ i (hi : i < D.bnd.length), i < k →
      ∀ t ∈ cidx ks (D.legChain D.bnd[i]), u i t < E.dimv (D.portDim D.bnd[i]) := by
  intro i hi hik t ht
  have hi' : i < (D.shapeTo E ks k).length := by
    unfold shapeTo; rw [List.length_map, List.length_take]; omega
  have e : (D.shapeTo E ks k)[i] = (E.dimv (D.portDim D.bnd[i]), (D.legChain D.bnd[i]).map ks) := by
    simp only [shapeTo, List.getElem_map, List.getElem_take]
  have := h i hi' t (by rw [e, Read.cidx_map]; exact ht)
  rwa [e] at this

/-- Values with `e` on the ends behind slot `k` are in range. -/
theorem join_lt {C : Diagram} {E : Env} {ks : ℕ → ℕ} {k : ℕ} {s : ℕ → List ℕ → ℕ}
    (hs : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx ks (C.legChain C.bnd[i]),
      s i t < E.dimv (C.portDim C.bnd[i]))
    (e : (q : Σ j : Fin (C.bnd.drop k).length, Copies ks (C.legChain (C.bnd.drop k)[j])) →
      Fin (E.dimv (C.portDim (C.bnd.drop k)[q.1]))) :
    ∀ i (hi : i < C.bnd.length), ∀ t ∈ cidx ks (C.legChain C.bnd[i]),
      tjoin ks C.legChain (C.bnd.drop k) k s e i t < E.dimv (C.portDim C.bnd[i]) := by
  intro p hp t ht
  by_cases h : p < k
  · rw [join_below _ h]; exact hs p hp h t ht
  · have h1 : p - k < (C.bnd.drop k).length := by rw [List.length_drop]; omega
    have h2 : C.bnd[p] = (C.bnd.drop k)[p - k] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [join_back _ (show p = k + (p - k) by omega)]
    rw [h2] at ht ⊢
    rw [dif_pos ⟨h1, ht⟩]
    exact (e ⟨⟨p - k, h1⟩, ⟨t, ht⟩⟩).2

/-- Slot values in range name an assignment in range of the linked copies. -/
theorem Diagram.Shut.named_range {C : Diagram} {L : List FLink} {b : DBox} (u : Shut C L b) {n : ℕ} {E : Env}
    {v : ℕ → List ℕ → ℕ} (hv : ∀ i (hi : i < C.bnd.length), ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      v i t < E.dimv (C.portDim C.bnd[i])) :
    ((C.linked L).famExpand n).InRange E (C.named (fun _ => n) v) := by
  have hlen : ((C.linked L).famExpand n).bnd.length = (C.SL fun _ => n).length := by
    simpa [Diagram.bdims] using congrArg List.length (u.bdims (n := n))
  intro p hp
  have hp' : p < (C.SL fun _ => n).length := hlen ▸ hp
  obtain ⟨hi, ht⟩ := (mem_SDom C _ _).1 ((SL_perm (D := C) _).mem_iff.1 (List.getElem_mem hp'))
  have := hv _ hi _ ht
  rw [u.bdims]
  unfold Diagram.named
  simp only [List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (show p < ((C.SL fun _ => n).map fun x => C.portDim (C.bnd.getD x.1 Port.dflt)).length
      by simpa using hp'), List.getElem_map]
  exact this

/-- The copies of a template with links of Z, X and F have such nodes. -/
theorem Diagram.Shut.plain {C : Diagram} {L : List FLink} {b : DBox} (u : Shut C L b) {n : ℕ}
    (h : ∀ y ∈ C.nodes, Plain y.kind) : ∀ y ∈ ((C.linked L).famExpand n).nodes, Plain y.kind := by
  rw [u.nodes]
  exact kind_expand Plain _ _ (C.opn L) h

namespace Read

/-! ## The meaning -/

/-- The text with its discards open, their ends behind its inputs. -/
def Src.openS (s : Src) : Src := { s with nodes := s.nodes.map openG, ins := s.ins ++ s.ends }

/-- The copy of a text with links and the links, its discards open, as `Src.flat` has them. -/
def Src.chain (s : Src) : FamDiagram × List ℕ := s.openS.srt.famOf (s.links.map (·.2))

/-- The number of copies. -/
def Src.count (s : Src) : ℕ := (s.boxes.map (·.mult)).headD 0

/-- The copies of a text with links, their discards open. -/
def Src.linkedCopies (s : Src) : Diagram := (s.chain.1.famExpand s.count).thinAll s.chain.2

/-- The entry times the conjugate entry of the copies, summed over the values of the discarded wires, at
the values `u` of the boundary ports and `u'` of their conjugates. -/
noncomputable def Src.trace (s : Src) (u u' : ℕ → List ℕ → ℕ) : ℂ :=
  if s.links = [] then s.opened.traced s.env id s.ends s.slots u u' else
    let C := s.chain.1.base
    trOver (fun _ => s.count) C.legChain (fun p => s.env.dimv (C.portDim p)) (C.bnd.drop s.slots) s.slots
      (fun v => s.linkedCopies.eval s.env (C.named (fun _ => s.count) v)) u u'

/-- The dimension of each boundary port and the counts of the boxes that copy it. -/
noncomputable def Src.form (s : Src) : List (ℕ × List ℕ) :=
  if s.links = [] then s.shape else s.chain.1.base.shapeTo s.env (fun _ => s.count) s.slots

/-- `X` and `Y` have ends of the same dimensions and the same value at all values of these ends. -/
def OneTensor (E : Env) (X Y : Diagram) : Prop :=
  X.bdims.map E.dimv = Y.bdims.map E.dimv ∧ ∀ σ, X.InRange E σ → X.eval E σ = Y.eval E σ

/-- The discards of the text have one input, its phaseless spiders no phase, and if it has links its
copies are the tensor `Src.linkedCopies`. -/
def Src.mayTrace (s : Src) : Prop :=
  s.phases.lookup 0 = none ∧ (s.nodes.filter (·.kind = .G)).map (fun n => (n.outs, n.ins)) =
      (s.nodes.filter (·.kind = .G)).map (fun n => ([], [n.dim])) ∧
    (s.links = [] ∨ ∃ X, s.openS.flat = some X ∧ OneTensor s.env X s.linkedCopies)

/-- At the values `vs` of the names left open, each used in a text, both texts are read, every leg is
placed once, one of them has a discard, the boundary ports agree in dimension and copies, and the texts are
the same channel: `u i t` is the value of boundary port `i` in copy `t`. -/
def SameChain (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧ ∃ a b : Src, readAt vs L = some a ∧ readAt vs R = some b ∧
    a.Once ∧ b.Once ∧ a.good ∧ b.good ∧ a.mayTrace ∧ b.mayTrace ∧ (a.mixed || b.mixed) = true ∧
    a.outs.length = b.outs.length ∧ a.form = b.form ∧
    ∀ u u' : ℕ → List ℕ → ℕ, FitsShape a.form u → FitsShape a.form u' →
      a.tot * (starRingEnd ℂ) a.tot * a.trace u u' = b.tot * (starRingEnd ℂ) b.tot * b.trace u u'

/-! ## A side -/

/-- The text `t` is read at `vs`, with `o` outputs, the scalar `s`, the shape `sh`, discards if `g`, and
the sum over its discards is `V`. -/
def SideV (vs : List (String × ℕ)) (g : Bool) (o : ℕ) (t : String) (s : ℂ) (sh : List (ℕ × List ℕ))
    (V : (ℕ → List ℕ → ℕ) → (ℕ → List ℕ → ℕ) → ℂ) : Prop :=
  ∃ S : Src, readAt vs t = some S ∧ S.Once ∧ S.good ∧ S.mayTrace ∧ S.mixed = g ∧ S.outs.length = o ∧
    S.tot = s ∧ S.form = sh ∧ ∀ u u', FitsShape sh u → FitsShape sh u' → S.trace u u' = V u u'

/-- A side without links. -/
theorem sideCh_side {vs : List (String × ℕ)} {g : Bool} {o k : ℕ} {t : String} {E : Env} {s : ℂ} {A : Diagram}
    (h : SideCh vs g o k t E s A) : SideV vs g o t s (A.shapeTo E E.mult k)
      fun u u' => A.traced E E.mult (A.bnd.drop k) k u u' := by
  obtain ⟨S, a1, a2, a3, ⟨m1, m2, m3⟩, a5, a6, a7, a8, a9⟩ := h
  refine ⟨S, a1, a2, a3, ⟨m2, m3, .inl m1⟩, a5, a6, a7, ?_, fun u u' hu hu' => ?_⟩
  · unfold Src.form; rw [if_pos m1]; exact a8
  · unfold Src.trace; rw [if_pos m1]; exact a9 u u' (fits_within hu) (fits_within hu')

theorem _root_.ArchytasZX.Read.SimB.legChain {E' E : Env} {X D : Diagram} (S : SimB E' E X D) :
    X.legChain = D.legChain := by
  have hn := nodeBoxes_congr S.boxes
  have hp : ∀ q, X.portBoxes q = D.portBoxes q := fun q => by
    unfold portBoxes; rw [walk_congr S.boxes, S.boxes, hn]
  funext q
  simp only [Diagram.legChain, Diagram.tail, Diagram.nodeChain, S.toSim.partner, hn, hp]
  cases D.partner q <;> rfl

/-- The closed conditions of `sideL_ok`: those of `chkSF` except the direction of the open ends. -/
def chkSD (K : List PhI) (dl : List ℕ) (X D : Diagram) (L : List (Port × Port)) (F : FamDiagram)
    (xs : List ℕ) : Bool :=
  nodesI id K X.nodes D.nodes && decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
    decide (X.wires.insertionSort (wireLe · ·) = D.wires) &&
    decide (X.boxes.map noMult = D.boxes.map noMult) && decide (X.boxes ≠ []) &&
    decide (L ≠ []) && (idxs X.nodes).all (dl.contains ·) &&
    decide ((X.nodes.map (·.dim)).head? = some 0) &&
    decide ((D.famOf L).1.base = F.base) && decide ((D.famOf L).1.links = F.links) &&
    decide ((D.famOf L).2 = xs) && F.pairs.isEmpty && F.ph.isEmpty && F.dim.isEmpty &&
    F.legs.isEmpty && decide (FamWired F) && decide F.FamFit && decide F.FamTyped && decide (F.ThinIds xs)

/-- Whether the copies of `X` are those of `F` without its spiders `xs`: `famly`, or one box without a leg per
copy whose chain has the template `F`. -/
def copied (X D : Diagram) (L : List (Port × Port)) (F : FamDiagram) (xs : List ℕ) : Bool :=
  famly X L || match D.boxes with
    | [b] => decide (X.boxes.map (·.nodes) = [b.nodes]) && !D.legged L b.nodes && chkFold D ⟨b, L⟩ F xs
    | _ => false

/-- The copies of a text whose chain has no leg per copy. -/
theorem flat_open {S : Src} {W E : Env} {X₀ D : Diagram} {F : FamDiagram} {xs : List ℕ} {L : List (Port × Port)}
    {k : ℕ} {b : DBox} (R : Sim W E S.srt D) (hd0 : W.dimv 0 = E.dimv 0) (h0 : ∀ j, E.phase 0 j = 0)
    (hph : ∀ j, ex (W.phase 0 j) = ex (E.phase 0 j)) (hX : S.dia = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = L) (hne : S.links ≠ []) (hlo : S.loops = [])
    (h5 : X₀.boxes.map (·.nodes) = [b.nodes]) (hg : D.legged L b.nodes = false)
    (hF : chkFold D ⟨b, L⟩ F xs = true) {Y : Diagram} (M : Sim W E Y ((F.famExpand k).thinAll xs)) :
    ∃ X, S.flat = some X ∧ OneTensor W X Y := by
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX
  obtain ⟨a, ha, e⟩ := List.map_eq_singleton_iff.1 h5
  rw [ha] at hB
  have N := R.expandOpen hd0 hph (c' := ⟨nb (fun _ => k) a, S.links.map (·.2)⟩) (c := ⟨b, L⟩) e hl k
  have d := open_fam (chkFold_ok hF) h0 k
  refine ⟨S.srt.expandOpen ⟨nb (fun _ => k) a, S.links.map (·.2)⟩ k, ?_, ?_, fun σ hσ => ?_⟩
  · unfold Src.flat
    rw [if_neg (by rw [hB]; simp), if_neg hne, if_neg (fun h => h hlo), hB]
    have hg' : S.dia.legged (S.links.map (·.2)) (nb (fun _ => k) a).nodes = false := by
      have ho : S.dia.bnd = D.bnd := R.bnd
      unfold Diagram.legged at hg ⊢
      rw [ho, hl, show (nb (fun _ => k) a).nodes = b.nodes from e]
      exact hg
    show (if S.dia.legged _ _ = true then _ else _) = _
    rw [hg']
    rfl
  · rw [N.bdims hd0, M.bdims hd0, d.1]
  · have hσ' : (D.expandOpen ⟨b, L⟩ k).InRange E σ := by
      unfold Diagram.InRange at hσ ⊢
      have hlen : (D.expandOpen ⟨b, L⟩ k).bnd.length = (S.srt.expandOpen ⟨nb (fun _ => k) a, S.links.map (·.2)⟩ k).bnd.length := by
        rw [N.bnd]
      intro i hi
      have := hσ i (hlen ▸ hi)
      have e : ∀ Z : Diagram, ∀ F : Env, i < Z.bnd.length → F.dimv (Z.bdims.getD i 0) = (Z.bdims.map F.dimv).getD i 0 := by
        intro Z F hZ
        have hZ' : i < Z.bdims.length := by simpa only [Diagram.bdims, List.length_map] using hZ
        rw [List.getD_eq_getElem _ _ hZ', List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hZ'), List.getElem_map]
      rw [e _ _ (hlen ▸ hi), N.bdims hd0] at this
      rwa [e _ _ hi]
    have := d.2 σ hσ'
    rw [one_mul, one_mul] at this
    rw [N.eval hd0, M.eval hd0]
    exact this

/-- A side with links: the opened text by indices is `D`, and `F` and `xs` its `famOf`. -/
theorem sideL_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ D : Diagram} {F : FamDiagram} {xs : List ℕ} {L : List (Port × Port)} {k o m : ℕ} {E : Env}
    {K : List PhI} {dl : List ℕ} {g : Bool} {sc : List Ex} {b : DBox}
    {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hc : (chkSD K dl X₀ D L F xs && copied X₀ D L F xs) = true) (hu : Shut F.base F.links b)
    (h0 : ∀ j, E.phase 0 j = 0) (ht : t = String.ofList l) (hr : readC cs l = some S)
    (ho : OwnS S false g sc ec) (hX : S.opened = subD E.dimv (fun _ => k) X₀)
    (hl : S.links.map (·.2) = L) (hlo : S.loops = []) (hz : S.phases.lookup 0 = none)
    (hG : (S.nodes.filter (·.kind = .G)).map (fun n => (n.outs, n.ins)) =
      (S.nodes.filter (·.kind = .G)).map fun n => ([], [n.dim]))
    (hn : S.outs.length = o) (hk : S.slots = m)
    (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideV vs g o t (totL sc ec) (F.base.shapeTo E (fun _ => k) m)
      fun u u' => F.base.famTraced F.links k E (F.base.bnd.drop m) m u u' := by
  subst ht hn hk
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc, h2⟩ := hc
  simp only [chkSD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, q2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, p1⟩, p2⟩,
    p3⟩, p4⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hc
  have hX' : S.openS.dia = subD E.dimv (fun _ => k) X₀ := hX
  have hne : S.links ≠ [] := fun e => h7 (by rw [← hl, e]; rfl)
  have hN : S.openS.nodes = X₀.nodes.map (subN E.dimv) := congrArg Diagram.nodes hX'
  have hB : S.boxes = X₀.boxes.map (nb fun _ => k) := congrArg Diagram.boxes hX'
  have hw : S.wires = X₀.wires := congrArg Diagram.wires hX'
  have hm : ∀ b ∈ S.boxes, b.mult = k := fun b hb => by
    rw [hB] at hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rfl
  have hcount : S.count = k := by
    unfold Src.count
    match hb : S.boxes with
    | [] => rw [hB] at hb; exact absurd (List.map_eq_nil_iff.1 hb) h6
    | c :: cs => exact hm c (by rw [hb]; exact List.mem_cons_self)
  have R : Sim S.env E S.openS.srt D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show List.Forall₂ _ S.openS.nodes _
      rw [hN]
      exact nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h8 i hi)
    · show S.wires.insertionSort _ = _
      rw [hw]; exact h4
    · exact (congrArg Diagram.outs hX').trans q2
    · exact (congrArg Diagram.ins hX').trans h3
  have hdims : S.openS.nodes.map (·.dim) = S.nodes.map (·.dim) := by
    show (S.nodes.map openG).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun n _ => ?_
    unfold openG
    simp only [Function.comp]
    split <;> rfl
  have hd0 : S.env.dimv 0 = E.dimv 0 := by
    rw [← head_dim (S := S.openS) (E := E) hN h9]
    show (S.nodes.map (·.dim)).headD 1 = (S.openS.nodes.map (·.dim)).headD 1
    rw [hdims]
  have hph := zero_phase (E := E) h0 hz
  have hb : S.openS.srt.boxes.map noMult = D.boxes.map noMult := by
    show S.boxes.map noMult = _
    rw [hB, List.map_map, ← h5]
    exact List.map_congr_left fun b _ => rfl
  obtain ⟨T, T1, T2⟩ := R.famOf hd0 hph hb L
  have hch : S.chain = S.openS.srt.famOf L := by unfold Src.chain; rw [hl]
  rw [← hch] at T T1 T2
  have T' : SimB S.env E S.chain.1.base F.base := by rw [← h10]; exact T
  have M : Sim S.env E S.linkedCopies ((F.famExpand k).thinAll xs) := by
    unfold Src.linkedCopies
    rw [T2, h12, hcount]
    exact (T'.famExpand (by rw [hch]; exact ⟨rfl, rfl, rfl, rfl⟩) ⟨p1, p2, p3, p4⟩ (T1.trans h11) k).thinAll xs
  have hcop : ∃ X, S.openS.flat = some X ∧ OneTensor S.env X S.linkedCopies := by
    unfold copied at h2
    rcases Bool.or_eq_true _ _ ▸ h2 with h2 | h2
    · have hfl := flat_fam (S := S.openS) (k := k) (by
        show famly S.openS.dia (S.links.map (·.2)) = true
        rw [hX', hl]; exact famly_sub h2) hm hne hlo
      refine ⟨S.linkedCopies, ?_, rfl, fun _ _ => rfl⟩
      rw [hfl]; unfold Src.linkedCopies Src.chain; rw [hcount]; rfl
    · split at h2
      · next b hb' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
        exact flat_open (S := S.openS) R hd0 h0 hph hX' hl hne hlo h2.1.1 h2.1.2 h2.2 M
      · exact absurd h2 (by simp)
  have hF : F.base.linked F.links = F := by
    obtain ⟨_, _, _, _, _, _⟩ := F
    simp only at p1 p2 p3 p4
    subst p1 p2 p3 p4
    rfl
  have hform : S.chain.1.base.shapeTo S.env (fun _ => k) S.slots = F.base.shapeTo E (fun _ => k) S.slots := by
    unfold Diagram.shapeTo
    rw [T'.toSim.bnd, SimB.legChain T']
    exact List.map_congr_left fun p _ => by rw [T'.toSim.portDim hd0]
  have htot : S.tot = totL sc ec := by simpa [Src.upt] using ho.upt
  refine ⟨S, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, ⟨hz, hG, .inr hcop⟩, ho.mixed, rfl, htot,
    ?_, fun u u' hu' hu'' => ?_⟩
  · unfold Src.form; rw [if_neg hne, hcount]; exact hform
  · unfold Src.trace
    rw [if_neg hne, hcount]
    simp only
    rw [famTraced_over, SimB.legChain T', T'.toSim.bnd,
      show (fun p => S.env.dimv (S.chain.1.base.portDim p)) = fun p => E.dimv (F.base.portDim p) from
        funext fun p => T'.toSim.portDim hd0 p]
    have key : ∀ {s : ℕ → List ℕ → ℕ}, FitsShape (F.base.shapeTo E (fun _ => k) S.slots) s →
        ∀ e : (q : Σ j : Fin (F.base.bnd.drop S.slots).length,
          Copies (fun _ => k) (F.base.legChain (F.base.bnd.drop S.slots)[j])) →
          Fin (E.dimv (F.base.portDim (F.base.bnd.drop S.slots)[q.1])),
        S.linkedCopies.eval S.env (S.chain.1.base.named (fun _ => k)
          (tjoin (fun _ => k) F.base.legChain (F.base.bnd.drop S.slots) S.slots s e)) =
          F.base.famEntry F.links k E (tjoin (fun _ => k) F.base.legChain (F.base.bnd.drop S.slots) S.slots s e) := by
      intro s hs e
      have hr := hu.named_range (n := k) (E := E) (join_lt (fits_within hs) e)
      rw [hF] at hr
      have hnm : ∀ v, S.chain.1.base.named (fun _ => k) v = F.base.named (fun _ => k) v := fun v => by
        funext p; unfold Diagram.named; rw [T'.SL]
      rw [M.eval hd0, hnm, (FamDiagram.fam_thin f4 f5 f6 E h0 k).eval _ hr]
      unfold famEntry
      rw [hF]
      rfl
    unfold trOver
    exact Finset.sum_congr rfl fun e _ => congrArg₂ (· * ·) (key hu' e)
      (congrArg (starRingEnd ℂ) (key hu'' e))

/-! ## The export's diagrams -/

/-- `X`, its places named by the slots of `D`, has the values `V` side by side. -/
def Holds (E : Env) (D X : Diagram) (ks : ℕ → ℕ) (o k : ℕ) (sh : List (ℕ × List ℕ))
    (V : (ℕ → List ℕ → ℕ) → (ℕ → List ℕ → ℕ) → ℂ) : Prop :=
  ∀ u u', FitsShape sh u → FitsShape sh u' → X.InRange E (D.named ks (beside o k u u')) ∧
    X.eval E (D.named ks (beside o k u u')) = V u u'

/-- The doubled chain has the value of the discards. -/
theorem holds_linked {C D : Diagram} {L M : List FLink} {b b' : DBox} {n a k : ℕ}
    {Os Fs Gs : List DNode} {c : ℕ → ℕ → ℕ} {cp : DNode → ℕ} {i j : List Port} {E : Env}
    (H : FamDoubled C D L M b b' a k (C.bnd.drop k) Os Fs Gs c cp i j) (hE : E.mult = fun _ => n)
    (h0 : ∀ j, E.phase 0 j = 0) (hr : ∀ n ∈ Os, ConjRow E n.kind n.dim n.ph (cp n))
    {E' : Env} (hE' : E = { E' with mult := fun _ => n }) (hk : ∀ y ∈ D.nodes, Plain y.kind) :
    Holds E' D ((D.linked M).famExpand n) (fun _ => n) a k (C.shapeTo E (fun _ => n) k)
      fun u u' => C.famTraced L n E (C.bnd.drop k) k u u' := by
  have h0' : ∀ j, ex (E.phase 0 j) = 1 := fun j => by rw [h0]; simp [ex]
  intro u u' hu hu'
  have hr' := H.shut'.named_range (H.beside_range (fits_within hu) (fits_within hu'))
  have he := eval_mult ((D.linked M).famExpand n) E' (fun _ => n) (H.shut'.plain hk)
    (D.named (fun _ => n) (beside a k u u'))
  rw [← hE'] at he
  refine ⟨by subst hE'; exact hr', he.symm.trans ?_⟩
  exact famEntry_doubled H hE h0' (fun n hn os is => val_conj (hr n hn) os is) (fits_within hu) (fits_within hu')

/-- The same without the spiders that join the copies. -/
theorem Holds.thin {F : FamDiagram} {xs : List ℕ} {E : Env} {D : Diagram} {ks : ℕ → ℕ} {n o k : ℕ}
    {sh : List (ℕ × List ℕ)} {V : (ℕ → List ℕ → ℕ) → (ℕ → List ℕ → ℕ) → ℂ}
    (h : Holds E D (F.famExpand n) ks o k sh V) (hf : F.FamFit) (ht : F.FamTyped) (hx : F.ThinIds xs)
    (h0 : ∀ j, E.phase 0 j = 0) : Holds E D ((F.famExpand n).thinAll xs) ks o k sh V := by
  intro u u' hu hu'
  obtain ⟨h1, h2⟩ := h u u' hu hu'
  have d := FamDiagram.fam_thin hf ht hx E h0 n
  refine ⟨?_, (d.eval _ h1).trans h2⟩
  have hl := congrArg List.length d.bdims
  simp only [Diagram.bdims, List.length_map] at hl
  unfold Diagram.InRange at h1 ⊢
  rw [d.bdims, hl]
  exact h1

theorem named_congr {D D' : Diagram} (hb : D.bndData = D'.bndData) (hk : D.keySig = D'.keySig) (ks : ℕ → ℕ)
    (v : ℕ → List ℕ → ℕ) : D.named ks v = D'.named ks v := by
  have : D.SL ks = D'.SL ks := by
    have := SLs_congr hb D.keySig ks
    rw [show D'.SL ks = D'.SLs D'.keySig ks from rfl, ← hk]
    exact this
  funext p
  unfold Diagram.named
  rw [this]

/-- Two texts whose doubled copies `X` and `X'` are equal are the same channel. -/
theorem sameChain_of {vs : List (String × ℕ)} {L R : String} {g g' : Bool} {o k : ℕ} {E : Env}
    {s s' t t' c : ℂ} {A A' D D' X X' : Diagram} {ks : ℕ → ℕ} {ns : List String}
    {V V' : (ℕ → List ℕ → ℕ) → (ℕ → List ℕ → ℕ) → ℂ}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (hm : (g || g') = true) (a : SideV vs g o L t (A.shapeTo E ks k) V) (b : SideV vs g' o R t' (A'.shapeTo E ks k) V')
    (hs : (A.bnd.take k).map (fun p => (A.portDim p, A.legChain p)) =
      (A'.bnd.take k).map fun p => (A'.portDim p, A'.legChain p))
    (hb : D.bndData = D'.bndData) (hk : D.keySig = D'.keySig) (h : DEqual E s X s' X')
    (d : Holds E D X ks o k (A.shapeTo E ks k) V) (d' : Holds E D' X' ks o k (A'.shapeTo E ks k) V')
    (h1 : t * (starRingEnd ℂ) t = c * s) (h2 : t' * (starRingEnd ℂ) t' = c * s') : SameChain vs L R := by
  have hsh : A.shapeTo E ks k = A'.shapeTo E ks k := by
    have := congrArg (List.map fun q : ℕ × List ℕ => (E.dimv q.1, q.2.map ks)) hs
    simpa only [Diagram.shapeTo, List.map_map, Function.comp_def] using this
  obtain ⟨S, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨S', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  refine ⟨uses_of hn hu, S, S', a1, b1, a2, b2, a3, b3, a4, b4, by rw [a5, b5, hm], a6.trans b6.symm,
    a8.trans (hsh.trans b8.symm), fun u u' w1 w2 => ?_⟩
  rw [a8] at w1 w2
  obtain ⟨r1, e1⟩ := d u u' w1 w2
  have e := h.2 _ r1
  rw [e1] at e
  rw [a9 u u' w1 w2]
  rw [hsh] at w1 w2
  rw [named_congr hb hk, (d' u u' w1 w2).2] at e
  rw [b9 u u' w1 w2, a7, b7, h1, h2, mul_assoc, mul_assoc, e]

end Read

end ArchytasZX
