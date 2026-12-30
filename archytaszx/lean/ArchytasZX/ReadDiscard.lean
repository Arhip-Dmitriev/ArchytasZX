/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadTrace
import ArchytasZX.ReadConj
import ArchytasZX.ReadBend
import ArchytasZX.ReadOpened
import ArchytasZX.ReadSide
import ArchytasZX.ReadSym

/-!
# Texts with discards and copies

`Src.opened` is the diagram of a text with each discard replaced by a wire to a further open end.
`Src.channel` is the value of the text as a channel: the sum over all values of these ends, in all copies,
of the entry times the conjugate entry, with the text's scalar and its conjugate. `SameChannel` states that
two texts are the same channel at given values of the names they leave open; ports are compared by their
place in the `outputs` and `inputs` lines and their copy. `sameChannel_of` proves it from the equality of
two diagrams that are the doubled ones by `Diagram.evalD_doubled`.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {A D₁ D₂ : Diagram}

/-- The traced sum with the copies of the open ends as lists. -/
noncomputable def sumEnds (m : ℕ) (L : Fin m → List (List ℕ)) (b : Fin m → ℕ) (f : (ℕ → List ℕ → ℕ) → ℂ) : ℂ :=
  letI (j : Fin m) : Fintype {t // t ∈ L j} := Fintype.subtype (L j).toFinset fun _ => List.mem_toFinset
  ∑ e : (q : Σ j : Fin m, {t // t ∈ L j}) → Fin (b q.1),
    f fun i t => if h : ∃ hj : i < m, t ∈ L ⟨i, hj⟩ then e ⟨⟨i, h.1⟩, ⟨t, h.2⟩⟩ else 0

theorem sumEnds_congr {m : ℕ} {L L' : Fin m → List (List ℕ)} {b b' : Fin m → ℕ}
    {f f' : (ℕ → List ℕ → ℕ) → ℂ} (hL : ∀ j, L j = L' j) (hb : ∀ j, b j = b' j)
    (hf : ∀ w : ℕ → List ℕ → ℕ, (∀ (i : ℕ) (hi : i < m), ∀ t ∈ L' ⟨i, hi⟩, w i t < b' ⟨i, hi⟩) → f w = f' w) :
    sumEnds m L b f = sumEnds m L' b' f' := by
  obtain rfl : L = L' := funext hL
  obtain rfl : b = b' := funext hb
  unfold sumEnds
  refine Finset.sum_congr rfl fun e _ => hf _ fun i hi t ht => ?_
  rw [dif_pos ⟨hi, ht⟩]
  exact (e _).2

/-- The slot values `s` below slot `k`, `w` from there on. -/
def joinW (k : ℕ) (s w : ℕ → List ℕ → ℕ) (i : ℕ) (t : List ℕ) : ℕ := if i < k then s i t else w (i - k) t

theorem traced_ends (E : Env) (ks : ℕ → ℕ) (env : List Port) (k : ℕ) (s s' : ℕ → List ℕ → ℕ) :
    A.traced E ks env k s s' = sumEnds env.length (fun j => cidx ks (A.legChain env[j]))
      (fun j => E.dimv (A.portDim env[j])) fun w =>
        A.openEntry E ks (joinW k s w) * (starRingEnd ℂ) (A.openEntry E ks (joinW k s' w)) := by
  unfold traced sumEnds
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun e => ?_
  rfl

/-- Slot values within the dimensions, below slot `k`. -/
def Within (A : Diagram) (E : Env) (ks : ℕ → ℕ) (k : ℕ) (s : ℕ → List ℕ → ℕ) : Prop :=
  ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]), s i t < E.dimv (A.portDim A.bnd[i])

theorem entry_rel {E' E : Env} {X D : Diagram} (R : Read.Rel E' E X (Read.numb E.mult D)) (hW : WF D)
    (hd : ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2) (hm : E'.mult = id) (v : ℕ → List ℕ → ℕ)
    (hv : ∀ i (hi : i < D.bnd.length), ∀ t ∈ cidx E.mult (D.legChain D.bnd[i]),
      v i t < E.dimv (D.portDim D.bnd[i])) : X.openEntry E' id v = D.openEntry E E.mult v := by
  have hN := Read.WF_numb E.mult D hW
  have hX := Read.Rel.wf R hN hd
  have hv' : ∀ i (hi : i < X.bnd.length), ∀ t ∈ cidx E'.mult (X.legChain X.bnd[i]),
      v i t < E'.dimv (X.portDim X.bnd[i]) := by
    intro i hi t ht
    have hb : X.bnd = D.bnd := show X.bnd = (Read.numb E.mult D).bnd from Read.Rel.bnd R
    have hi' : i < D.bnd.length := hb ▸ hi
    have e : X.bnd[i] = D.bnd[i] := by simp only [hb]
    rw [e] at ht ⊢
    have hl : D.bnd[i] ∈ (Read.numb E.mult D).legs := bnd_legs hN (List.getElem_mem (l := D.bnd) hi')
    rw [hm, Read.Rel.legChain R hN, Read.legChain_numb, Read.cidx_map] at ht
    rw [Read.Rel.portDim R hN hl]
    exact hv i hi' t ht
  have h1 := entry_evalD hX v hv'
  rw [hm] at h1
  rw [h1, entry_evalD hW v hv, Read.Rel.evalD R hN, Read.evalD_numb]

/-- Related diagrams have the same trace. -/
theorem traced_rel {E' E : Env} {X D : Diagram} (R : Read.Rel E' E X (Read.numb E.mult D)) (hW : WF D)
    (hd : ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2) (hm : E'.mult = id) {env : List Port} {k : ℕ}
    (hk : k ≤ D.bnd.length) (he : D.bnd.drop k = env) {s s' : ℕ → List ℕ → ℕ} (hs : D.Within E E.mult k s)
    (hs' : D.Within E E.mult k s') : X.traced E' id env k s s' = D.traced E E.mult env k s s' := by
  have hN := Read.WF_numb E.mult D hW
  rw [traced_ends, traced_ends]
  subst he
  have mem : ∀ j : Fin (D.bnd.drop k).length, (D.bnd.drop k)[j] ∈ (Read.numb E.mult D).legs := fun j =>
    bnd_legs hN (List.mem_of_mem_drop (List.getElem_mem (l := D.bnd.drop k) j.2))
  refine sumEnds_congr (fun j => ?_) (fun j => ?_) fun w hw => ?_
  · rw [Read.Rel.legChain R hN, Read.legChain_numb, Read.cidx_map]
  · exact Read.Rel.portDim R hN (mem j)
  · have lt : ∀ s : ℕ → List ℕ → ℕ, D.Within E E.mult k s → ∀ i (hi : i < D.bnd.length),
        ∀ t ∈ cidx E.mult (D.legChain D.bnd[i]), joinW k s w i t < E.dimv (D.portDim D.bnd[i]) := by
      intro s hs i hi t ht
      unfold joinW
      split_ifs with h
      · exact hs i hi h t ht
      · have hj : i - k < (D.bnd.drop k).length := by rw [List.length_drop]; omega
        have e : (D.bnd.drop k)[i - k] = D.bnd[i] := by
          rw [List.getElem_drop]; congr 1; omega
        have := hw (i - k) hj t (by show t ∈ cidx E.mult (D.legChain (D.bnd.drop k)[i - k]); rw [e]; exact ht)
        have e' : E.dimv (D.portDim (D.bnd.drop k)[i - k]) = E.dimv (D.portDim D.bnd[i]) := by rw [e]
        exact lt_of_lt_of_eq this e'
    rw [entry_rel R hW hd hm _ (lt s hs), entry_rel R hW hd hm _ (lt s' hs')]

/-- Equal expansions in one key order have equal digit sums. -/
theorem evalD_of_DEqual (hW₁ : WF D₁) (hW₂ : WF D₂) {E : Env} {s₁ s₂ : ℂ} (hb : D₁.bndData = D₂.bndData)
    (h : DEqual E s₁ (D₁.expandK E.mult) s₂ (D₂.expandKs D₁.keySig E.mult)) (v : ℕ → List ℕ → ℕ)
    (hv : D₁.Within E E.mult D₁.bnd.length v) :
    s₁ * D₁.evalD E E.mult v = s₂ * D₂.evalD E E.mult v := by
  rw [← expandKs_keySig] at h
  set sg := D₁.keySig
  let σ : ℕ → ℕ := fun p => v ((D₁.SLs sg E.mult).getD p (0, [])).1 ((D₁.SLs sg E.mult).getD p (0, [])).2
  have hS : D₂.SLs sg E.mult = D₁.SLs sg E.mult := (SLs_congr hb sg E.mult).symm
  have r1 : ∀ {D : Diagram}, D.SLs sg E.mult = D₁.SLs sg E.mult → ∀ i (hi : i < D.bnd.length),
      ∀ t ∈ cidx E.mult (D.legChain D.bnd[i]), D.readKs sg E.mult σ i t = v i t := by
    intro D hD i hi t ht
    have hx : (i, t) ∈ D₁.SLs sg E.mult := by
      rw [← hD]
      exact (SLs_perm sg E.mult).mem_iff.2 ((mem_SDom D _ _).2 ⟨hi, ht⟩)
    have hk := List.idxOf_lt_length_of_mem hx
    simp only [readKs, σ, hD]
    rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk]
  have hR : (D₁.expandKs sg E.mult).InRange E σ := by
    intro p hp
    have hl : (D₁.expandKs sg E.mult).bnd.length = (D₁.SLs sg E.mult).length := by
      simpa [bdims] using congrArg List.length (bdims_expandKs hW₁ sg E.mult)
    have hp' : p < (D₁.SLs sg E.mult).length := hl ▸ hp
    obtain ⟨hi, ht⟩ := (mem_SDom D₁ _ _).1 ((SLs_perm sg E.mult).mem_iff.1 (List.getElem_mem hp'))
    have e1 : ((D₁.SLs sg E.mult).map fun x => D₁.portDim (D₁.bnd.getD x.1 Port.dflt)).getD p 0 =
        D₁.portDim D₁.bnd[(D₁.SLs sg E.mult)[p].1] := by
      rw [List.getD_eq_getElem ((D₁.SLs sg E.mult).map _) _ (by simpa using hp'), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    rw [bdims_expandKs hW₁]
    refine lt_of_lt_of_eq ?_ (congrArg E.dimv e1).symm
    simp only [σ]
    rw [List.getD_eq_getElem _ _ hp']
    exact hv _ hi hi _ ht
  have hR2 : (D₂.expandKs sg E.mult).InRange E σ := by
    have hl := congrArg List.length h.1
    simp only [Diagram.bdims, List.length_map] at hl
    unfold Diagram.InRange at hR ⊢
    rw [← h.1, ← hl]; exact hR
  have := h.2 σ hR
  rw [eval_expandKs_evalD hW₁ sg E σ hR, eval_expandKs_evalD hW₂ sg E σ hR2] at this
  rwa [evalD_slots hW₁ E E.mult _ v (r1 rfl), evalD_slots hW₂ E E.mult _ v (r1 hS)] at this

/-- `D'` is `D` with wires outside the boxes cut by Z spiders, one after another. -/
inductive Cuts : Diagram → Diagram → Prop
  | none (D : Diagram) : Cuts D D
  | cut {D D' D'' : Diagram} {x d : ℕ} {p q : Port} {W : List (Port × Port)} (H : Bent D D' x d p q W)
    (hW : WF D) (hW' : WF D') (r : Cuts D' D'') : Cuts D D''

theorem Cuts.eval {D D' : Diagram} (h : Cuts D D') (E : Env) (h0 : ∀ j, ex (E.phase 0 j) = 1)
    (v : ℕ → List ℕ → ℕ) (hv : ∀ i (hi : i < D'.bnd.length), ∀ t ∈ cidx E.mult (D'.legChain D'.bnd[i]),
      v i t < E.dimv (D'.portDim D'.bnd[i])) :
    (∀ i (hi : i < D.bnd.length), ∀ t ∈ cidx E.mult (D.legChain D.bnd[i]), v i t < E.dimv (D.portDim D.bnd[i])) ∧
      D'.evalD E E.mult v = D.evalD E E.mult v := by
  induction h with
  | none => exact ⟨hv, rfl⟩
  | cut H hW hW' _ ih =>
    obtain ⟨h1, h2⟩ := ih hv
    exact ⟨H.range hW E _ v h1, h2.trans (evalD_bent H hW hW' E _ h0 v h1)⟩

/-- `D` has the value of `A` with the slots from `k` on traced out, `o` its number of outputs. -/
def Traces (A D : Diagram) (E : Env) (o k : ℕ) : Prop :=
  ∀ u u', A.Within E E.mult k u → A.Within E E.mult k u' →
    D.Within E E.mult D.bnd.length (beside o k u u') ∧
      D.evalD E E.mult (beside o k u u') = A.traced E E.mult (A.bnd.drop k) k u u'

theorem traces_of {A D DD : Diagram} {o k : ℕ} {Os Fs Gs : List DNode} {c : ℕ → ℕ → ℕ} {cp : DNode → ℕ}
    (H : Doubled A DD o k (A.bnd.drop k) Os Fs Gs c cp) (hW : WF A) (hD : WF DD) (hc : Cuts D DD) (E : Env)
    (h0 : ∀ j, E.phase 0 j = 0) (hr : ∀ n ∈ Os, ConjRow E n.kind n.dim n.ph (cp n)) : Traces A D E o k := by
  have h0' : ∀ j, ex (E.phase 0 j) = 1 := fun j => by rw [h0]; simp [ex]
  intro u u' hu hu'
  obtain ⟨h1, h2⟩ := hc.eval E h0' _ (H.beside_lt hW hu hu')
  exact ⟨fun i hi _ => h1 i hi, h2.symm.trans
    (evalD_doubled H hW hD E u u' h0' (fun n hn os is => val_conj (hr n hn) os is) hu hu')⟩

/-- The nodes `ns` are phaseless spiders or have no phase, each its own conjugate. -/
theorem conj_plain {E : Env} (h0 : ∀ j, E.phase 0 j = 0) {ns : List DNode}
    (h : (ns.all fun n => match n.kind with
      | .Z | .X => n.ph == 0
      | .W | .B | .S => true
      | _ => false) = true) : ∀ n ∈ ns, ConjRow E n.kind n.dim n.ph n.ph := by
  intro n hn
  have := List.all_eq_true.1 h n hn
  have h0' : ∀ j, ex (E.phase 0 j) = 1 := fun j => by rw [h0]; simp [ex]
  obtain ⟨i, kind, dim, ph, os, is⟩ := n
  cases kind <;> simp only [beq_iff_eq, Bool.false_eq_true] at this
  · subst this; exact ConjRow.zero (.inl rfl) _ h0'
  · subst this; exact ConjRow.zero (.inr rfl) _ h0'
  all_goals first | exact trivial | rfl

/-- Two phases that add up to an integer are conjugate. -/
theorem conj_ex {a b : ℝ} (h : ∃ m : ℤ, a + b = m) : ex a = (starRingEnd ℂ) (ex b) := by
  obtain ⟨m, h⟩ := h
  obtain rfl : a = m - b := by linarith
  unfold ex
  rw [← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by simp [Complex.conj_ofReal, map_ofNat]; ring⟩

theorem _root_.ArchytasZX.ConjRow.ofZ {E : Env} {d p q : ℕ} (h : ∀ k, ∃ m : ℤ, E.phase q k + E.phase p k = m) :
    ConjRow E .Z d p q := fun k _ => conj_ex (h k)

theorem _root_.ArchytasZX.ConjRow.ofX {E : Env} {d p q : ℕ} (hd : E.dimv d = 2)
    (h : ∀ k, ∃ m : ℤ, E.phase q k + E.phase p k = m) : ConjRow E .X d p q := fun k hk => by
  have e : flip (E.dimv d) k = k := by
    rw [hd] at hk ⊢
    unfold flip
    omega
  rw [e]
  exact conj_ex (h k)

/-- The nodes `ns` are phaseless, or their phase rows and those of their conjugates are listed in `T`. -/
theorem conj_listed {E : Env} (h0 : ∀ j, E.phase 0 j = 0) {T : List (Kind × ℕ × ℕ × ℕ)}
    (hT : ∀ r ∈ T, ConjRow E r.1 r.2.1 r.2.2.1 r.2.2.2) {ns : List DNode} {cp : DNode → ℕ}
    (h : (ns.all fun n => T.contains (n.kind, n.dim, n.ph, cp n) || (cp n == n.ph && match n.kind with
      | .Z | .X => n.ph == 0
      | .W | .B | .S => true
      | _ => false)) = true) : ∀ n ∈ ns, ConjRow E n.kind n.dim n.ph (cp n) := by
  intro n hn
  rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.1 h n hn with h' | h'
  · exact hT _ (List.contains_iff_mem.1 h')
  · rw [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1]
    exact conj_plain h0 (ns := [n]) (by simpa using h'.2) n (List.mem_singleton.2 rfl)

end Diagram

namespace Read

open Diagram

/-! ## The meaning -/

/-- The ports of the text's boundary lines. -/
def Src.slots (s : Src) : ℕ := s.outs.length + s.ins.length

/-- The text has no links, its discards have one input, its phaseless spiders no phase. -/
def Src.mayOpen (s : Src) : Prop :=
  s.links = [] ∧ s.phases.lookup 0 = none ∧
    (s.nodes.filter (·.kind = .G)).map (fun n => (n.outs, n.ins)) =
      (s.nodes.filter (·.kind = .G)).map fun n => ([], [n.dim])

/-- The entry of the text as a channel, at the values `u` of its ports and `u'` of their conjugates. -/
noncomputable def Src.channel (s : Src) (u u' : ℕ → List ℕ → ℕ) : ℂ :=
  s.tot * (starRingEnd ℂ) s.tot * s.opened.traced s.env id s.ends s.slots u u'

/-- The dimension of each boundary port and the counts of the boxes that copy it. -/
noncomputable def Src.shape (s : Src) : List (ℕ × List ℕ) :=
  (s.outs ++ s.ins).map fun p => (s.env.dimv (s.opened.portDim p), s.opened.legChain p)

/-- At the values `vs` of the names left open, each used in a text, both texts are read, every leg is
placed once, one of them has a discard, the boundary ports agree in dimension and copies, and the texts are
the same channel: `u i t` is the value of boundary port `i` in copy `t`. -/
def SameChannel (vs : List (String × ℕ)) (L R : String) : Prop :=
  (∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true) ∧ ∃ a b : Src, readAt vs L = some a ∧ readAt vs R = some b ∧
    a.Once ∧ b.Once ∧ a.good ∧ b.good ∧ a.mayOpen ∧ b.mayOpen ∧ (a.mixed || b.mixed) = true ∧
    a.outs.length = b.outs.length ∧ a.shape = b.shape ∧
    ∀ u u' : ℕ → List ℕ → ℕ,
      (∀ i (hi : i < a.shape.length), ∀ t ∈ cidx id a.shape[i].2, u i t < a.shape[i].1 ∧ u' i t < a.shape[i].1) →
      a.channel u u' = b.channel u u'

/-! ## A side -/

/-- The text `t` is read at `vs` as the diagram `A` over `E`, open from slot `k` on, with `o` outputs, the
scalar `s`, and discards if `g`. -/
def SideCh (vs : List (String × ℕ)) (g : Bool) (o k : ℕ) (t : String) (E : Env) (s : ℂ) (A : Diagram) : Prop :=
  ∃ S : Src, readAt vs t = some S ∧ S.Once ∧ S.good ∧ S.mayOpen ∧ S.mixed = g ∧ S.outs.length = o ∧
    S.tot = s ∧ S.shape = (A.bnd.take k).map (fun p => (E.dimv (A.portDim p), (A.legChain p).map E.mult)) ∧
    ∀ u u', A.Within E E.mult k u → A.Within E E.mult k u' →
      S.opened.traced S.env id S.ends S.slots u u' = A.traced E E.mult (A.bnd.drop k) k u u'

/-- `A` is the diagram `X₀` by indices up to the direction and order of wires and phase indices. -/
def chkCh (K : List PhI) (dl : List ℕ) (k : ℕ) (X A : Diagram) : Bool :=
  nodesI id K X.nodes A.nodes && decide (X.outs = A.outs) && decide (X.ins = A.ins) &&
    X.wires.all (fun w => A.wires.contains w || A.wires.contains (w.2, w.1)) &&
    A.wires.all (fun w => X.wires.contains w || X.wires.contains (w.2, w.1)) &&
    decide (X.wires.length = A.wires.length) && decide (X.boxes = A.boxes) &&
    (idxs X.nodes).all (dl.contains ·) && decide (k ≤ A.bnd.length)

theorem sideCh_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs) {S : Src}
    {X₀ A : Diagram} {E : Env} {K : List PhI} {dl : List ℕ} {g : Bool} {o k : ℕ}
    {sc : List Ex} {ec : List (Ex × ℕ)} {C : List PhC} {t : String} {l : List Char}
    (hW : WF A) (ht : t = String.ofList l) (hr : readC cs l = some S) (ho : OwnS S false g sc ec)
    (hX : S.opened = subD E.dimv E.mult X₀) (hl : S.mayOpen) (hn : S.outs.length = o) (hk : S.slots = k)
    (hw : S.opened.wires.map (fun w => S.opened.portDim w.1) = S.opened.wires.map fun w => S.opened.portDim w.2)
    (hc : chkCh K dl k X₀ A = true) (hpos : ∀ i ∈ dl, 0 < E.dimv i) (hK : K.map (PhI.cls S) = C)
    (hD : K.map (PhI.dimS E S) = K.map fun p => E.dimv p.2.1) (hC : ∀ c ∈ C, c.OK E) :
    SideCh vs g o k t E (totL sc ec) A := by
  subst ht hn hk
  simp only [chkCh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  have hn := nodesI_ok (env_dimv S) (PhI.ok_of hK hD hC) _ _ h1 fun i hi => hpos i (h8 i hi)
  have R : Rel S.env E S.opened (numb E.mult A) := by
    rw [hX]
    exact ⟨hn, h2, h3, h4, h5, h6, by simp only [subD, numb, h7]⟩
  have hN := WF_numb E.mult A hW
  have hb : S.opened.bnd = A.bnd := show S.opened.bnd = (numb E.mult A).bnd from Rel.bnd R
  have hs : A.bnd = (S.outs ++ S.ins) ++ S.ends := by
    rw [← hb]; simp [Src.opened, Diagram.bnd]
  have hlen : S.slots = (S.outs ++ S.ins).length := by simp [Src.slots]
  have htake : A.bnd.take S.slots = S.outs ++ S.ins := by rw [hs, hlen, List.take_left]
  have hdrop : A.bnd.drop S.slots = S.ends := by rw [hs, hlen, List.drop_left]
  have htot : S.tot = totL sc ec := by simpa [Src.upt] using ho.upt
  refine ⟨S, (readAt_ofList hv l).trans hr, once_ok ho.once, ho.good, hl, ho.mixed, rfl, htot, ?_, ?_⟩
  · rw [htake]
    refine List.map_congr_left fun p hp => ?_
    have hp' : p ∈ (numb E.mult A).legs := bnd_legs hN (show p ∈ A.bnd by rw [hs]; exact List.mem_append_left _ hp)
    rw [Rel.portDim R hN hp', Rel.legChain R hN, legChain_numb]
    rfl
  · intro u u' hu hu'
    rw [hdrop]
    exact traced_rel R hW (List.map_inj_left.1 hw) rfl h9 hdrop hu hu'

/-- Two texts whose doubled diagrams `D` and `D'` are equal are the same channel. -/
theorem sameChannel_of {vs : List (String × ℕ)} {L R : String} {g g' : Bool} {o k : ℕ} {E : Env}
    {s s' t t' c : ℂ} {A A' D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (hm : (g || g') = true) (a : SideCh vs g o k L E t A) (b : SideCh vs g' o k R E t' A')
    (hs : (A.bnd.take k).map (fun p => (A.portDim p, A.legChain p)) =
      (A'.bnd.take k).map fun p => (A'.portDim p, A'.legChain p))
    (hD : WF D) (hD' : WF D') (hb : D.bndData = D'.bndData)
    (h : DEqual E s (D.expandK E.mult) s' (D'.expandKs D.keySig E.mult))
    (d : Traces A D E o k) (d' : Traces A' D' E o k)
    (h1 : t * (starRingEnd ℂ) t = c * s) (h2 : t' * (starRingEnd ℂ) t' = c * s') : SameChannel vs L R := by
  obtain ⟨S, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨S', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hsh : S.shape = S'.shape := by
    rw [a8, b8]
    have := congrArg (List.map fun q : ℕ × List ℕ => (E.dimv q.1, q.2.map E.mult)) hs
    simpa only [List.map_map, Function.comp_def] using this
  have within : ∀ {X : Diagram} {S : Src}, S.shape = (X.bnd.take k).map
      (fun p => (E.dimv (X.portDim p), (X.legChain p).map E.mult)) → ∀ w : ℕ → List ℕ → ℕ,
      (∀ i (hi : i < S.shape.length), ∀ t ∈ cidx id S.shape[i].2, w i t < S.shape[i].1) → X.Within E E.mult k w := by
    intro X S hS w hw i hi hik t ht
    have hi' : i < S.shape.length := by rw [hS, List.length_map, List.length_take]; omega
    have e : S.shape[i] = (E.dimv (X.portDim X.bnd[i]), (X.legChain X.bnd[i]).map E.mult) := by
      simp only [hS, List.getElem_map, List.getElem_take]
    have := hw i hi' t (by rw [e, cidx_map]; exact ht)
    rwa [e] at this
  refine ⟨uses_of hn hu, S, S', a1, b1, a2, b2, a3, b3, a4, b4, by rw [a5, b5, hm], a6.trans b6.symm, hsh,
    fun u u' hr => ?_⟩
  have w1 := within a8 u fun i hi t ht => (hr i hi t ht).1
  have w2 := within a8 u' fun i hi t ht => (hr i hi t ht).2
  rw [hsh] at hr
  have w3 := within b8 u fun i hi t ht => (hr i hi t ht).1
  have w4 := within b8 u' fun i hi t ht => (hr i hi t ht).2
  unfold Src.channel
  rw [a9 u u' w1 w2, b9 u u' w3 w4, ← (d u u' w1 w2).2, ← (d' u u' w3 w4).2, a7, b7, h1, h2, mul_assoc,
    mul_assoc, evalD_of_DEqual hD hD' hb h _ (d u u' w1 w2).1]

end Read

/-- A sum of phases is one of the integers 0, 1 and -1, for each case of its table. -/
macro "conj_phase" : tactic => `(tactic| (
  try split_ifs
  all_goals first
    | (refine ⟨0, ?_⟩; push_cast; ring1)
    | (refine ⟨1, ?_⟩; push_cast; ring1)
    | (refine ⟨-1, ?_⟩; push_cast; ring1)))

end ArchytasZX
