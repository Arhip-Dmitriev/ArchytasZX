/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadCheck
import ArchytasZX.ReadOpen
import ArchytasZX.OrderKS

/-!
# Sides with chains, and sides without boxes in a boxed statement

`sideO_ok`: a text with one `chain` box against `expandOpen`. `sideN_ok`: a text without boxes
against the expansion of a diagram without boxes.
-/

namespace ArchytasZX.Read

open Diagram DBridge KRec

/-- The dimensions of the boundary legs and then of the wires, numbered. -/
def _root_.ArchytasZX.Diagram.slotDims (D : Diagram) : List (ℕ × ℕ) :=
  (D.bdims ++ (List.range D.wires.length).map D.wireDim).zipIdx.map fun p => (p.2, p.1)

/-- `Sim`, computed: `c` counts the legs of `D`. -/
noncomputable def simB (c : ℕ) (E : Env) (phb : Bool → ℕ → ℕ → ℕ → Bool) (X D : Diagram) : Bool :=
  andK (goN id E.dimv phb X.nodes D.nodes 0 0 c)
    (decide (X.wires = D.wires) && decide (X.outs = D.outs) && decide (X.ins = D.ins))

theorem simB_ok {c : ℕ} {E' E : Env} {phb : Bool → ℕ → ℕ → ℕ → Bool} {X D : Diagram}
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb) (h : simB c E phb X D = true) :
    Sim E' E X D := by
  simp only [simB, andK_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  exact ⟨(goN_ok rfl hg hp _ _ _ _ _ h1).all, h2, h3, h4⟩

/-- A text with one `chain` box, copied `k` times, against `D` with the chain `cD`. -/
noncomputable def chkO (c o k : ℕ) (E : Env) (PL : List PhC) (sc : List Ex) (ec : List (Ex × ℕ))
    (m g : Bool) (D : Diagram) (cD : DChain) (r : Option Src) : Bool :=
  Option.rec false (fun S => andK (ownB S.phases sc ec g S) (andK S.onceb
    (andK (decide (m = false ∧ (S.up m).links ≠ [] ∧
        (S.up m).boxes.map (fun b => (b.mult, b.nodes)) = [(k, cD.box.nodes)] ∧
        (S.up m).links.map (·.2) = cD.links ∧ S.phases.lookup 0 = none ∧ (S.up m).loops = [] ∧
        (S.up m).dia.legged cD.links cD.box.nodes = false))
      (andK (Nat.beq (S.env.dimv 0) (E.dimv 0)) (andK (Nat.beq (D.expandOpen cD k).outs.length o)
        (simB c E (phbL PL E.dimv S) (S.up m).srt D)))))) r

theorem sideO_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {c o k : ℕ} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {cD : DChain} {E : Env} {s : ℂ} {t : String} {l : List Char}
    (hF : D.OpenWF cD) (h0 : ∀ j, E.phase 0 j = 0) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkO c o k E PL sc ec m g D cD (readC cs l) = true) :
    SideAt vs m g o t E s (D.expandOpen cD k) := by
  subst ht
  cases hr : readC cs l with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some S =>
    rw [hr] at h
    have h' : andK (ownB S.phases sc ec g S) (andK S.onceb
      (andK (decide (m = false ∧ (S.up m).links ≠ [] ∧
        (S.up m).boxes.map (fun b => (b.mult, b.nodes)) = [(k, cD.box.nodes)] ∧
        (S.up m).links.map (·.2) = cD.links ∧ S.phases.lookup 0 = none ∧ (S.up m).loops = [] ∧
        (S.up m).dia.legged cD.links cD.box.nodes = false))
      (andK (Nat.beq (S.env.dimv 0) (E.dimv 0)) (andK (Nat.beq (D.expandOpen cD k).outs.length o)
        (simB c E (phbL PL E.dimv S) (S.up m).srt D))))) = true := h
    simp only [andK_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h'
    obtain ⟨h1, h2, ⟨hm, h3, h4, h5, h6, h6', hg⟩, h7, h8, h9⟩ := h'
    subst hm
    obtain ⟨o1, o2, o3⟩ := own_ok (m := false) h1
    obtain ⟨b, hb, e⟩ := List.map_eq_singleton_iff.1 h4
    simp only [Prod.mk.injEq] at e
    have hq : ∀ j, ex (S.env.phase 0 j) = ex (E.phase 0 j) := fun j => by
      rw [h0]
      congr 1
      show phaseAt ((S.phases.lookup 0).getD []) j = 0
      rw [h6]
      simp [phaseAt, at_]
    have R := (simB_ok (env_dimv S) (phbL_ok hp) h9).expandOpen h7 hq
      (c' := ⟨b, (S.up false).links.map (·.2)⟩) (c := cD) e.2 h5 k
    have r1 := (congrArg List.length R.outs).trans h8
    have r2 := R.bdims h7
    have r3 := R.eval h7
    have r4 := placed_of (R.good (Diagram.good_expandOpen hF k))
    generalize D.expandOpen cD k = Z at r1 r2 r3 r4 ⊢
    refine ⟨S, _, (readAt_ofList hv l).trans hr, once_ok h2, o1, o2, ?_, r4, r1, r2, o3.trans hs,
      fun σ _ => r3 σ⟩
    have hb' : S.boxes = [b] := hb
    have h3' : S.links ≠ [] := h3
    have h6'' : S.loops = [] := h6'
    show S.flat = _
    unfold Src.flat
    rw [if_neg (by rw [hb']; simp), if_neg h3', if_neg (fun h => h h6''), hb']
    have hg' : S.dia.legged (S.links.map (·.2)) b.nodes = false := by
      rw [e.2, show S.links.map (·.2) = cD.links from h5]; exact hg
    simp only [e.1, hg', Bool.false_eq_true, if_false]
    rfl

theorem wired_of_WF {D : Diagram} (h : WF D) : Wired D :=
  ⟨h.ids, ends_nodup_of_WF h, fun _ => ((BBridge.perm_ends _ _).symm.trans h.perm).mem_iff⟩

theorem sideN_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D D' : Diagram} {E : Env} {s : ℂ} {t : String} {l : List Char} (hW : WF D) (hD : D' = D)
    (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkP T E.dimv PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D' := by
  subst hD
  exact sideW_ok hv (wired_of_WF hW) hW.wdim hp hs ht h

end ArchytasZX.Read
