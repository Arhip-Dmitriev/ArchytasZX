/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadSide
import ArchytasZX.StdFamForm

/-!
# The outputs of an expansion

`outs_expandK`: where outputs are `out` legs and inputs `in` legs, `D.expandK ks` has one output for
each copy of each output of `D`.
-/

namespace ArchytasZX.Read

open Diagram

/-- Outputs are `out` legs, inputs `in` legs. -/
def Facing (D : Diagram) : Prop := (∀ p ∈ D.outs, p.out = true) ∧ ∀ p ∈ D.ins, p.out = false

instance (D : Diagram) : Decidable (Facing D) := inferInstanceAs (Decidable (_ ∧ _))

theorem out_growImg {g : Port → Bool} {k : ℕ} {p q : Port} (h : q ∈ growImg g k p) :
    q.out = p.out := by
  unfold growImg at h
  split_ifs at h
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; rfl
  · obtain rfl := List.mem_singleton.1 h; rfl

theorem out_nimg {D : Diagram} {b : DBox} {k : ℕ} {p q : Port} (h : q ∈ D.nimg b k p) :
    q.out = p.out := by
  unfold nimg at h
  split_ifs at h
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; rfl
  · exact out_growImg h

theorem out_spliceN {D : Diagram} {b : DBox} {k : ℕ} {o : Bool} {l : List Port}
    (hl : ∀ p ∈ l, p.out = o) : ∀ q ∈ D.spliceN b k l, q.out = o := by
  intro q hq
  have img : ∀ l' : List Port, (∀ p ∈ l', p ∈ l) → q ∈ l'.flatMap (D.nimg b k) → q.out = o := by
    intro l' h' hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    rw [out_nimg hq, hl p (h' p hp)]
  unfold spliceN at hq
  simp only at hq
  split_ifs at hq
  · exact img l (fun _ h => h) hq
  · rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact img _ (fun _ h => List.mem_of_mem_take h) hq
      · obtain ⟨j, -, hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        exact hl p (List.mem_of_mem_filter hp)
    · exact img _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_filter h)) hq

theorem Facing.gather {D : Diagram} (h : Facing D) (b : DBox) : Facing (D.gather b) := by
  obtain ⟨o, i, e, ho, hi⟩ := gather_eq D b
  rw [e]
  exact ⟨fun p hp => h.1 p (ho.mem_iff.1 hp), fun p hp => h.2 p (hi.mem_iff.1 hp)⟩

theorem Facing.step {D : Diagram} (h : Facing D) (ks : ℕ → ℕ) (b : DBox) :
    Facing (D.step ks b) := by
  have h' : Facing (if ks b.mult = 0 then D.gather b else D) := by
    split_ifs
    · exact h.gather b
    · exact h
  unfold Diagram.step
  split_ifs with hb
  · exact ⟨out_spliceN h'.1, out_spliceN h'.2⟩
  · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      rw [out_growImg hq, h'.1 p hp]
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      rw [out_growImg hq, h'.2 p hp]

/-- `f` keeps the side of each boundary digit's leg. -/
def Keeps (D D' : Diagram) (ks : ℕ → ℕ) (f : ℕ × List ℕ → ℕ × List ℕ) : Prop :=
  ∀ x ∈ D.SDom ks, (D'.bnd.getD (f x).1 Port.dflt).out = (D.bnd.getD x.1 Port.dflt).out

theorem Keeps.comp {D₁ D₂ D₃ : Diagram} {ks : ℕ → ℕ} {f g : ℕ × List ℕ → ℕ × List ℕ}
    (h₁ : Keeps D₁ D₂ ks f) (m : ∀ x ∈ D₁.SDom ks, f x ∈ D₂.SDom ks) (h₂ : Keeps D₂ D₃ ks g) :
    Keeps D₁ D₃ ks (g ∘ f) := fun x hx => (h₂ _ (m x hx)).trans (h₁ x hx)

theorem keeps_ix {D D' : Diagram} {ks : ℕ → ℕ} {φ : Port → List ℕ → Port × List ℕ}
    (h : BndBij D D' ks φ)
    (ho : ∀ p ∈ D.bnd, ∀ t ∈ cidx ks (D.legChain p), (φ p t).1.out = p.out) :
    Keeps D D' ks (ixMap D D' φ) := by
  intro x hx
  obtain ⟨hi, ht⟩ := (mem_SDom D ks x).1 hx
  have hg : D.bnd.getD x.1 Port.dflt = D.bnd[x.1] := List.getD_eq_getElem _ _ hi
  have hlt := List.idxOf_lt_length_of_mem (h.into _ (List.getElem_mem hi) _ ht).1
  simp only [ixMap, hg, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  exact ho _ (List.getElem_mem hi) _ ht

theorem keeps_step {D : Diagram} {ks : ℕ → ℕ} (hW : WF D) {b : DBox} (hb : b ∈ D.boxes)
    (hleaf : ∀ y ∈ D.boxes, y.parent ≠ some b.id) : Keeps D (D.step ks b) ks (D.stepIx ks b) := by
  obtain ⟨o, i, e, ho, hi⟩ := gather_eq D b
  set D₀ := if ks b.mult = 0 then D.gather b else D with hD₀
  set o' := if ks b.mult = 0 then o else D.outs with ho'
  set i' := if ks b.mult = 0 then i else D.ins with hi'
  have hD₀' : D₀ = { D with outs := o', ins := i' } := by
    rw [hD₀, ho', hi']; split_ifs
    · exact e
    · rfl
  have h0 : BndBij D D₀ ks (fun p t => (p, t)) := by
    rw [hD₀']
    exact bij_perm hW _ _ (by rw [ho']; split_ifs <;> simp [ho]) (by rw [hi']; split_ifs <;> simp [hi])
  have k0 := keeps_ix h0 fun _ _ _ _ => rfl
  obtain ⟨hW₀, hb₀⟩ := pre_facts D b (ks b.mult) hW
  rw [← hD₀] at hW₀ hb₀
  have hb' : b ∈ D₀.boxes := hb₀ ▸ hb
  have hleaf' : ∀ y ∈ D₀.boxes, y.parent ≠ some b.id := hb₀ ▸ hleaf
  unfold Diagram.step stepIx expandNode expandPort
  rw [← hD₀]
  split_ifs with hbp
  · have h := cn_split ks hW₀ hb' hleaf' hbp
    exact k0.comp h0.ix.mem (keeps_ix (bij_node hW₀ hb' hleaf' hbp) fun p hp t ht =>
      out_nimg (h.into p (h.bl p hp) t ht).1)
  · have hbn : b.nodes = [] := (hW.kinds b hb).resolve_right hbp
    exact k0.comp h0.ix.mem (keeps_ix (bij_port rfl hW₀ hb' hbn hleaf') fun p hp t ht =>
      out_growImg (φP_spec D₀ b _ rfl hW₀ hb' hbn hleaf' p (bnd_legs hW₀ hp) t ht).1)

theorem keeps_fuel {ks : ℕ → ℕ} : ∀ (f : ℕ) (D : Diagram), WF D → D.boxes.length < f → Facing D →
    Keeps D (expandFuel ks f D) ks (bidxFuel ks f D) ∧ Facing (expandFuel ks f D) := by
  intro f
  induction f with
  | zero => intro D _ h; omega
  | succ f ih =>
    intro D hW hf hD
    rw [expandFuel_succ]
    simp only [bidxFuel]
    cases hp : D.pick with
    | none => exact ⟨fun _ _ => rfl, hD⟩
    | some b =>
      obtain ⟨hb, hleaf⟩ := pick_some hp
      obtain ⟨-, hW', hlt⟩ := step_facts D ks hW hb hleaf
        ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩
      obtain ⟨h1, h2⟩ := ih _ hW' (by omega) (hD.step ks b)
      exact ⟨(keeps_step hW hb hleaf).comp (stepIx_bij hW hb hleaf).mem h1, h2⟩

/-- How many legs outputs with these chains of counts become. -/
def outN (ks : ℕ → ℕ) (cs : List (List ℕ)) : ℕ := (cs.map fun c => (cidx ks c).length).sum

theorem countP_facing {D : Diagram} (h : Facing D) : D.bnd.countP (·.out) = D.outs.length := by
  rw [Diagram.bnd, List.countP_append, List.countP_eq_length.2 (fun p hp => h.1 p hp),
    List.countP_eq_zero.2 (fun p hp => by simp [h.2 p hp]), add_zero]

theorem outs_expandK {D : Diagram} (hW : WF D) (h : Facing D) (ks : ℕ → ℕ) :
    (D.expandK ks).outs.length = outN ks (D.outs.map D.legChain) := by
  obtain ⟨k, f⟩ := keeps_fuel (ks := ks) (D.boxes.length + 1) D hW (by omega) h
  rw [expandK_outs hW ks, ← countP_facing (D := D.expand ks) f, ← (L_perm hW ks).countP_eq,
    List.countP_map, (SL_perm ks).countP_eq]
  have e : ∀ x ∈ D.SDom ks, ((fun p : Port => p.out) ∘
      fun x => (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt) x = (D.bnd.getD x.1 Port.dflt).out :=
    fun x hx => k x hx
  rw [List.countP_congr fun x hx => by rw [e x hx]]
  have s : D.SDom ks = (List.range D.bnd.length).flatMap fun i =>
      (cidx ks (D.legChain (D.bnd.getD i Port.dflt))).map (i, ·) := rfl
  rw [s, List.countP_flatMap]
  have m : (List.range D.bnd.length).map ((List.countP fun x => (D.bnd.getD x.1 Port.dflt).out) ∘
      fun i => (cidx ks (D.legChain (D.bnd.getD i Port.dflt))).map (i, ·)) =
      D.bnd.map fun p => if p.out then (cidx ks (D.legChain p)).length else 0 := by
    have r := congrArg (List.map fun p : Port =>
      if p.out then (cidx ks (D.legChain p)).length else 0) (range_getD D.bnd)
    rw [List.map_map] at r
    refine Eq.trans (List.map_congr_left fun i _ => ?_) r
    simp only [Function.comp, List.countP_map]
    cases ho : (D.bnd.getD i Port.dflt).out
    · rw [if_neg (by simp), List.countP_eq_zero.2 fun a _ => by
        show ¬ (D.bnd.getD i Port.dflt).out = true
        rw [ho]; simp]
    · rw [if_pos rfl]
      exact List.countP_eq_length.2 fun a _ => ho
  rw [m, Diagram.bnd, List.map_append, List.sum_append,
    List.map_congr_left (l := D.ins) (g := fun _ => 0) (fun p hp => by simp [h.2 p hp]),
    List.map_congr_left (l := D.outs) (g := fun p => (cidx ks (D.legChain p)).length)
      (fun p hp => by simp [h.1 p hp])]
  simp [outN, Function.comp_def]

/-- The state of a flat diagram before its first box is expanded. -/
theorem stage_start (B : Diagram) (n : ℕ) : Stage B B n (fun _ => false) (fun x _ => x) id := by
  refine ⟨?_, ?_, fun y hy => ⟨hy, fun _ _ => rfl⟩, fun y hy => .inl hy, fun x hx => by simp at hx,
    fun _ _ => rfl, fun x _ x' _ j hj j' hj' e => ?_, fun _ _ => rfl, fun x hx => ?_,
    fun x _ => ⟨rfl, rfl⟩⟩
  · simp [cps, nodeCopy]
  · simp [cps, onCopy]
  · simp only [cps, Bool.false_eq_true, ite_false, List.mem_singleton] at hj hj'
    exact ⟨e, hj.trans hj'.symm⟩
  · obtain ⟨hi, -⟩ := (mem_SDom B _ x).1 hx
    simp only [id, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

/-- Without wires that cross `b`, copying `b` changes nodes, legs and boxes whatever the wires. -/
theorem copy_same {N : List DNode} {W W' : List (Port × Port)} {o i : List Port} {bx : List DBox}
    {b : DBox} {n : ℕ} (h : crossP ⟨N, W, o, i, bx⟩ b = fun _ => false)
    (h' : crossP ⟨N, W', o, i, bx⟩ b = fun _ => false) :
    copyNodes ⟨N, W', o, i, bx⟩ b n = { copyNodes ⟨N, W, o, i, bx⟩ b n with
      wires := (copyNodes ⟨N, W', o, i, bx⟩ b n).wires } := by
  have e : nimg ⟨N, W, o, i, bx⟩ b n = nimg ⟨N, W', o, i, bx⟩ b n := by
    funext p
    simp only [nimg, h, h']
    rfl
  simp only [copyNodes, spliceN, e, h, h']
  rfl

/-- The outputs of two flat diagrams that differ in their wires only. -/
theorem outs_same {B B' : Diagram} (hF : B.Flat) (hF' : B'.Flat) {n : ℕ} : ∀ (fu : ℕ)
    {N : List DNode} {W W' : List (Port × Port)} {o i : List Port} {bx : List DBox}
    {S S' : ℕ → Bool} {f f' : ℕ → ℕ → ℕ} {g g' : ℕ × List ℕ → ℕ × List ℕ},
    Stage B ⟨N, W, o, i, bx⟩ n S f g → Stage B' ⟨N, W', o, i, bx⟩ n S' f' g' →
    (expandFuel (fun _ => n) fu ⟨N, W, o, i, bx⟩).outs =
      (expandFuel (fun _ => n) fu ⟨N, W', o, i, bx⟩).outs
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fu + 1, N, W, W', o, i, bx, S, S', f, f', g, g', h, h' => by
    rw [expandFuel_succ, expandFuel_succ]
    have hq : Diagram.pick ⟨N, W', o, i, bx⟩ = Diagram.pick ⟨N, W, o, i, bx⟩ := rfl
    rw [hq]
    cases hp : Diagram.pick ⟨N, W, o, i, bx⟩ with
    | none => rfl
    | some b =>
      obtain ⟨hb, -⟩ := pick_some hp
      have hb' : b ∈ (⟨N, W', o, i, bx⟩ : Diagram).boxes := hb
      obtain ⟨⟨hbp, hbq, -⟩, -⟩ := hF.1 b (h.boxes b hb).1
      have st : ∀ Y : Diagram, Y.step (fun _ => n) b = Y.copyNodes b n := fun Y => by
        unfold Diagram.step
        rw [ite_eq_left hbq, expandNode_none Y b hbp]
      have s := h.step hF hb
      have s' := h'.step hF' hb'
      have e' := copy_same (n := n) (funext (h.cross hF hb)) (funext (h'.cross hF' hb'))
      generalize (copyNodes ⟨N, W', o, i, bx⟩ b n).wires = W₁' at e'
      rcases e : copyNodes ⟨N, W, o, i, bx⟩ b n with ⟨N₁, W₁, o₁, i₁, b₁⟩
      rw [e] at e'
      simp only [st]
      rw [e, e']
      rw [e] at s
      rw [e'] at s'
      exact outs_same hF hF' fu s s'

/-- The template of `F` with each link's inner and outer ends wired to each other. -/
def closed (F : FamDiagram) : Diagram :=
  { F.base with wires := F.base.wires ++ F.links.flatMap fun l => [(l.l1, l.l2), (l.e1, l.e2)] }

/-- Every leg of `F` is in one place, its boxes side by side. -/
def FamWired (F : FamDiagram) : Prop := (closed F).WFb ∧ (closed F).Flat

instance (F : FamDiagram) : Decidable (FamWired F) := by unfold FamWired; infer_instance

theorem outs_family {F : FamDiagram} (hW : FamWired F) (hF : F.base.Flat) (h : Facing F.base) (n : ℕ) :
    (F.base.expandK fun _ => n).outs.length = outN (fun _ => n) (F.base.outs.map F.base.legChain) := by
  have c : ∀ q ∈ F.base.bnd, (closed F).legChain q = F.base.legChain q := fun q hq => by
    rw [hF.legChain_bnd hq, hW.2.legChain_bnd (p := q) hq]
    exact nodeChain_congr (D := F.base) (D' := closed F) rfl _
  have e : ((closed F).expandK fun _ => n).outs.length =
      outN (fun _ => n) (F.base.outs.map F.base.legChain) :=
    (outs_expandK (WF_of_WFb hW.1) (show Facing (closed F) from h) fun _ => n).trans <|
      congrArg (outN _) (List.map_congr_left fun q hq => c q (List.mem_append_left _ hq))
  refine Eq.trans ?_ e
  have o : (F.base.expand fun _ => n).outs = ((closed F).expand fun _ => n).outs :=
    outs_same hF hW.2 _ (stage_start F.base n) (stage_start (closed F) n)
  have d : (F.base.SDom fun _ => n) = (closed F).SDom fun _ => n := by
    refine List.flatMap_congr fun i hi => ?_
    have hi : i < F.base.bnd.length := List.mem_range.1 hi
    show _ = (cidx _ ((closed F).legChain (F.base.bnd.getD i Port.dflt))).map (i, ·)
    rw [c _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]
  simp only [expandK, List.length_take, List.length_map, o, (SL_perm _).length_eq, d]

end ArchytasZX.Read
