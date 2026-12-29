/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainSplit
import ArchytasZX.ReadFam

/-!
# One chain box as a family diagram

`fold_matches`: `D.expandChain c k` and `F.famExpand k`, `F` the template of `D` with the links of `c`, are
one diagram up to node ids, in any dimensions. `open_fam`: `X.expandOpen c k` equals
`(F.famExpand k).thinAll xs`, the spiders on the open ends taken away on both sides.
-/

namespace ArchytasZX.Read

open Diagram DBridge FamDiagram

theorem forall₂_flatMap_mem {α β γ : Type*} {R : β → γ → Prop} : ∀ {l : List α} {f : α → List β}
    {g : α → List γ}, (∀ x ∈ l, List.Forall₂ R (f x) (g x)) → List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _, _, _ => .nil
  | x :: l, f, g, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self)
      (forall₂_flatMap_mem fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_map_mem {α β γ : Type*} {R : β → γ → Prop} : ∀ {l : List α} {f : α → β}
    {g : α → γ}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _, _, _ => .nil
  | x :: _, _, _, h => .cons (h x List.mem_cons_self)
      (forall₂_map_mem fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem wired_of_good {D : Diagram} (h : D.Good) : Wired D := by
  have hp : (ends D).Perm (D.nodes.flatMap DNode.legs) := by
    refine List.Perm.trans ?_ h.2
    unfold ends Diagram.bnd
    exact List.Perm.refl _
  exact ⟨h.1, hp.nodup_iff.2 (legs_nodup _ h.1), fun p => hp.mem_iff⟩

theorem expandChain_ends {D : Diagram} {c : DChain} (h : D.ChainFit c) (k : ℕ) :
    (D.expandChain c k).outs = D.outs ∧ (D.expandChain c k).ins = D.ins := by
  have hc := h.closed
  have hs : ∀ refs : List Port, (∀ p ∈ refs, p.node ∉ c.box.nodes) →
      (D.chainBase c).spliceN c.box k refs = refs := by
    intro refs hr
    have hf : refs.filter (inS c.box) = [] :=
      List.filter_eq_nil_iff.2 fun p hp => by simpa [inS] using hr p hp
    unfold spliceN
    simp only [hf, ite_true]
    rw [List.flatMap_congr (g := fun p => [p]) fun p hp => hc.nimg_out k p (hr p hp)]
    simp
  exact ⟨hs _ fun p hp => hc.bnd p (List.mem_append_left _ hp),
    hs _ fun p hp => hc.bnd p (List.mem_append_right _ hp)⟩

theorem outs_dropEnds : ∀ (es : List (Port × Port)) (X : Diagram),
    (X.dropEnds es).outs.length = X.outs.length
  | [], _ => rfl
  | e :: es, X => by
    refine (outs_dropEnds es (X.dropEnd e)).trans ?_
    unfold dropEnd
    split <;> simp

theorem outs_expandOpen {D : Diagram} {c : DChain} (h : D.OpenFit c) (k : ℕ) :
    (D.expandOpen c k).outs.length = D.outs.length := by
  unfold expandOpen
  rw [outs_dropEnds, (expandChain_ends h.1 k).1]
  simp [hold]

theorem open_good {D : Diagram} {c : DChain} (h : D.OpenFit c) (k : ℕ) : (D.expandOpen c k).Good :=
  (eval_dropEnds ⟨id, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩ (fun _ => rfl) (D.held c)
    (good_chain h.1 k) (typed_chain h.1 h.2.1 k)
    (fun e he => (h.2.2.2 e he).expand h.1 k) h.2.2.1).good

/-- The template conditions of `fold_matches`, each decided by the kernel. -/
structure FoldOK (D : Diagram) (c : DChain) (F : FamDiagram) : Prop where
  split : D.split c [] F.base.boxes = F
  fit : F.FamFit
  typed : F.FamTyped
  wf : FamWired F
  face : Facing F.base
  box : ∀ n ∈ D.nodes, F.base.boxed n.id = decide (n.id ∈ c.box.nodes)
  kinds : ∀ n ∈ D.nodes, n.kind ∈ ([.Z, .X, .ZW, .B, .S, .F, .T, .Ti, .W] : List Kind)
  ch : ∀ p ∈ D.bnd, F.base.legChain p = []
  sl : F.base.SL (fun _ => 0) = (List.range D.bnd.length).map (·, [])

theorem nodeR_self {E : Env} {ν : ℕ → ℕ} {m n : DNode} (hk : n.kind ∈
    ([.Z, .X, .ZW, .B, .S, .F, .T, .Ti, .W] : List Kind)) (h : m = { n with id := ν n.id }) :
    NodeR ν E E m n := by
  subst h
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold PhR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem fold_matches {D : Diagram} {c : DChain} {F : FamDiagram} (h : D.ChainFit c)
    (H : FoldOK D c F) (k : ℕ) : ∃ ν, ∀ E, Matches E (D.expandChain c k) E (F.famExpand k) ν id
      fun _ => false := by
  obtain ⟨hF, hfit, ht, hwf, hfc, hbox, hkd, hch, hsl⟩ := H
  have hc := h.closed
  have hnod : F.base.nodes = D.nodes := by rw [← hF]; rfl
  have hwir : F.base.wires = (D.chainBase c).wires := by rw [← hF]; rfl
  have hout : F.base.outs = D.outs := by rw [← hF]; rfl
  have hins : F.base.ins = D.ins := by rw [← hF]; rfl
  have hlnk : F.links = c.links.map fun l => (⟨l.1, l.2, (D.partner l.1).getD Port.dflt,
      (D.partner l.2).getD Port.dflt⟩ : FLink) := by rw [← hF]; simp [split]
  have hprs : F.pairs = [] := by rw [← hF]; rfl
  have hphs : F.ph = [] := by rw [← hF]; rfl
  have hdms : F.dim = [] := by rw [← hF]; rfl
  have hlgs : F.legs = [] := by rw [← hF]; rfl
  obtain ⟨f, R⟩ := exists_read hfit k
  have hbx : ∀ x ∈ D.nodes.map (·.id), F.base.boxed x = decide (x ∈ c.box.nodes) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hbox y hy
  let nm : ℕ × ℕ → ℕ := fun a => if a.1 ∈ c.box.nodes then D.cpId c.box a.2 a.1 else a.1
  let P : ℕ → ℕ × ℕ → Prop := fun y a => a.1 ∈ D.nodes.map (·.id) ∧ a.2 ∈ cps k (F.base.boxed a.1) ∧
    f a.1 a.2 = y
  classical
  let ν : ℕ → ℕ := fun y => if e : ∃ a, P y a then nm e.choose else 0
  have hν : ∀ x ∈ D.nodes.map (·.id), ∀ j ∈ cps k (F.base.boxed x), ν (f x j) = nm (x, j) := by
    intro x hx j hj
    have e : ∃ a, P (f x j) a := ⟨(x, j), hx, hj, rfl⟩
    obtain ⟨e1, e2, e3⟩ := e.choose_spec
    have := R.named.inj _ (hnod ▸ e1) _ (hnod ▸ hx) _ e2 _ hj e3
    show (if e : ∃ a, P (f x j) a then nm e.choose else 0) = _
    rw [dif_pos e]
    exact congrArg nm (Prod.ext this.1 this.2)
  have hown : ∀ x ∈ D.nodes.map (·.id), x ∉ c.box.nodes → f x 0 = x ∧ ν x = x := fun x hx hn => by
    have hb : F.base.boxed x = false := by rw [hbx x hx]; simpa using hn
    have h1 := R.named.own x hb
    refine ⟨h1, ?_⟩
    have := hν x hx 0 (by simp [cps, hb])
    rw [h1] at this
    rw [this]
    simp [nm, hn]
  have hin : ∀ x ∈ D.nodes.map (·.id), x ∈ c.box.nodes → ∀ j < k, ν (f x j) = D.cpId c.box j x := by
    intro x hx hn j hj
    rw [hν x hx j (by rw [hbx x hx]; simp [cps, hn, hj])]
    simp [nm, hn]
  have hG := R.good hfit
  have hN : (F.famExpand k).nodes = D.nodes.flatMap fun x =>
      (cps k (F.base.boxed x.id)).map fun j => ({ x with id := f x.id j } : DNode) := by
    rw [R.nodes, hprs, List.zipIdx_nil, List.flatMap_nil, List.append_nil, hnod]
    refine List.flatMap_congr fun x _ => List.map_congr_left fun j _ => ?_
    have hs : ∀ o (ds : List ℕ), F.side k x.id j o ds = ds := fun o ds => by
      simp only [FamDiagram.side, cnt_plain k hprs, growC_one, hlgs, ixAt, List.lookup_nil, map_getD]
    simp only [copyOf, hs, hphs, hdms, ixAt, List.lookup_nil]
  have hleg : ∀ j q, F.leg k f j q 0 = ⟨f q.node j, q.out, q.pos⟩ := fun j q => by
    simp only [leg, cnt_plain k hprs, posC_one, Nat.add_zero]
  have hpl : ∀ {q}, q ∈ F.places → q.node ∈ D.nodes.map (·.id) := fun hq =>
    hnod ▸ places_node hfit hq
  have hout' : ∀ p ∈ D.bnd, p.node ∈ D.nodes.map (·.id) ∧ p.node ∉ c.box.nodes := fun p hp =>
    ⟨hpl (mem_places_bnd (F := F) (by unfold Diagram.bnd; rw [hout, hins]; exact hp)), hc.bnd p hp⟩
  have hb : (F.famExpand k).bnd = D.bnd := by
    have hB : F.base.bnd = D.bnd := by unfold Diagram.bnd; rw [hout, hins]
    have hcs : ∀ ks : ℕ → ℕ, F.base.SDom ks =
        (List.range D.bnd.length).flatMap fun i => [(i, [])] := fun ks => by
      unfold SDom
      rw [hB]
      refine List.flatMap_congr fun i hi => ?_
      have hi := List.mem_range.1 hi
      rw [List.getD_eq_getElem _ _ hi, hch _ (List.getElem_mem hi)]
      rfl
    have hs : F.base.SL (fun _ => k) = (List.range D.bnd.length).map (·, []) := by
      rw [← hsl]
      unfold SL
      rw [hcs, hcs]
    rw [R.bnd]
    unfold FamDiagram.slots
    rw [hs, List.map_map, List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < D.bnd.length := by simpa using h1
    obtain ⟨m1, m2⟩ := hout' _ (List.getElem_mem hi)
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.headD_nil, place, hleg,
      hB, List.getD_eq_getElem _ _ hi, (hown _ m1 m2).1]
  have hol : (F.famExpand k).outs.length = D.outs.length := by
    rw [famExpand_links ⟨hprs, hphs, hdms, hlgs⟩]
    show (F.base.expandK fun _ => k).outs.length = _
    rw [outs_family hwf hfit.2.1 hfc, hout]
    unfold outN
    rw [List.map_map, List.map_congr_left (g := fun _ => 1) fun p hp => ?_]
    · simp
    · simp only [Function.comp_apply, hch p (List.mem_append_left _ hp)]
      rfl
  obtain ⟨bo, bi⟩ := List.append_inj (show (F.famExpand k).outs ++ (F.famExpand k).ins =
    D.outs ++ D.ins from hb) hol
  have hol' := expandChain_ends h k
  have hren : ∀ p ∈ D.bnd, renP ν p = p := fun p hp => by
    obtain ⟨m1, m2⟩ := hout' p hp
    unfold renP
    rw [(hown _ m1 m2).2]
  have hwires : (D.expandChain c k).wires =
      (F.famExpand k).wires.map fun w => (renP ν w.1, renP ν w.2) := by
    rw [R.wires, hc.wires_expand k, List.map_map]
    unfold wireKeys
    rw [hprs, List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.map_append, List.map_flatMap,
      List.map_flatMap, hwir, hlnk, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun w hw => ?_
      have hw' : w ∈ F.base.wires := hwir ▸ hw
      have m1 := hpl (mem_places_wire (F := F) hw' (q := w.1) (by simp))
      have m2 := hpl (mem_places_wire (F := F) hw' (q := w.2) (by simp))
      have hs := hc.side w hw
      unfold chainWire
      rw [hbx _ m1, List.map_map]
      split_ifs with hn
      · simp only [cps, hn, decide_true, if_true]
        refine List.map_congr_left fun j hj => ?_
        have hj := List.mem_range.1 hj
        simp only [Function.comp_apply, FWire.ends, place, hleg, renP, hin _ m1 hn j hj,
          hin _ m2 (hs.1 hn) j hj, cpPort]
      · have hn2 : w.2.node ∉ c.box.nodes := fun e => hn (hs.2 e)
        simp only [cps, hn, decide_false, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
          Function.comp_apply, FWire.ends, place, hleg, renP, (hown _ m1 hn).1, (hown _ m1 hn).2,
          (hown _ m2 hn2).1, (hown _ m2 hn2).2]
    · refine List.flatMap_congr fun l hl => ?_
      obtain ⟨s1, s2, -, -⟩ := h.2.2.2.2.2.2 l hl
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 s1
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 s2
      have hl' : (⟨l.1, l.2, P, Q⟩ : FLink) ∈ F.links := by
        rw [hlnk]
        exact List.mem_map.2 ⟨l, hl, by rw [hP, hQ]; rfl⟩
      obtain ⟨b1, b2, b3, b4⟩ := hfit.2.2.2.1 _ hl'
      have m1 := hpl (mem_places_link (F := F) hl' (q := l.1) (by simp))
      have m2 := hpl (mem_places_link (F := F) hl' (q := l.2) (by simp))
      have m3 := hpl (mem_places_link (F := F) hl' (q := P) (by simp))
      have m4 := hpl (mem_places_link (F := F) hl' (q := Q) (by simp))
      simp only [hbx _ m1, hbx _ m2, hbx _ m3, hbx _ m4, decide_eq_true_eq, decide_eq_false_iff_not]
        at b1 b2 b3 b4
      have r1 : ∀ j < k, renP ν ⟨f l.1.node j, l.1.out, l.1.pos⟩ = D.cpPort c.box j l.1 :=
        fun j hj => by simp only [renP, hin _ m1 b1 j hj, cpPort]
      have r2 : ∀ j < k, renP ν ⟨f l.2.node j, l.2.out, l.2.pos⟩ = D.cpPort c.box j l.2 :=
        fun j hj => by simp only [renP, hin _ m2 b2 j hj, cpPort]
      have r3 : renP ν ⟨f P.node 0, P.out, P.pos⟩ = P := by
        simp only [renP, (hown _ m3 b3).1, (hown _ m3 b3).2]
      have r4 : renP ν ⟨f Q.node 0, Q.out, Q.pos⟩ = Q := by
        simp only [renP, (hown _ m4 b4).1, (hown _ m4 b4).2]
      unfold Diagram.linkWires
      rw [hP, hQ]
      simp only [hc.chainEnd, Option.getD_some]
      rcases k with _ | m
      · simp [FWire.ends, place, hleg, r3, r4]
      · rw [if_neg (Nat.succ_ne_zero m), List.range_succ_eq_map, List.range_succ (n := m)]
        simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append,
          Nat.add_sub_cancel, List.cons.injEq, List.append_cancel_right_eq]
        refine ⟨?_, ?_⟩
        · simp [FWire.ends, place, hleg, r4, r2 0 (by omega)]
        · congr 1
          · refine List.map_congr_left fun j hj => ?_
            have hj := List.mem_range.1 hj
            simp only [Function.comp_apply, FWire.ends, Nat.succ_eq_add_one, Nat.add_sub_cancel,
              Nat.succ_ne_zero, if_false, show j + 1 ≠ m + 1 by omega, place, hleg,
              r1 j (by omega), r2 (j + 1) (by omega)]
          · simp [FWire.ends, place, hleg, r3, r1 m (by omega)]
  have hids : ∀ a ∈ (F.famExpand k).nodes, ∃ x ∈ D.nodes.map (·.id),
      ∃ j ∈ cps k (F.base.boxed x), a.id = f x j := fun a ha => by
    rw [hN] at ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact ⟨x.id, List.mem_map_of_mem hx, j, hj, rfl⟩
  refine ⟨ν, fun E => ⟨wired_of_good hG, ?_, ?_, ?_, ?_, by rw [hwires, List.length_map],
    fun j hj => hj, fun i _ j _ e => e, fun j hj hj' => ?_⟩⟩
  · intro a ha b hb e
    obtain ⟨x, hx, j, hj, ea⟩ := hids a ha
    obtain ⟨x', hx', j', hj', eb⟩ := hids b hb
    rw [ea, eb] at e ⊢
    rw [hν x hx j hj, hν x' hx' j' hj'] at e
    simp only [nm] at e
    have l1 := lt_fresh D hx
    have l2 := lt_fresh D hx'
    split_ifs at e with n1 n2 n2
    · obtain ⟨rfl, rfl⟩ := cpId_inj D c.box n1 n2 e
      rfl
    · have := fresh_le_cpId D c.box j x; omega
    · have := fresh_le_cpId D c.box j' x'; omega
    · subst e
      have hb0 : F.base.boxed x = false := by rw [hbx x hx]; simpa using n1
      simp only [cps, hb0, Bool.false_eq_true, if_false, List.mem_singleton] at hj hj'
      rw [hj, hj']
  · rw [hN, hc.nodes_expand k]
    refine forall₂_flatMap_mem fun x hx => ?_
    have hx' : x.id ∈ D.nodes.map (·.id) := List.mem_map_of_mem hx
    rw [hbox x hx]
    split_ifs with hn
    · simp only [cps, hn, decide_true, if_true]
      refine forall₂_map_mem fun j hj => nodeR_self (hkd x hx) ?_
      simp only [cpNodeAt, hin _ hx' hn j (List.mem_range.1 hj)]
    · simp only [cps, hn, decide_false, Bool.false_eq_true, if_false, List.map_cons, List.map_nil]
      refine .cons (nodeR_self (hkd x hx) ?_) .nil
      simp only [(hown _ hx' hn).1, (hown _ hx' hn).2]
  · rw [hol'.1, bo]
    exact ((List.map_congr_left fun p hp => hren p (List.mem_append_left _ hp)).trans
      (List.map_id' _)).symm
  · rw [hol'.2, bi]
    exact ((List.map_congr_left fun p hp => hren p (List.mem_append_right _ hp)).trans
      (List.map_id' _)).symm
  · simp only [swapIf, id, Bool.false_eq_true, if_false]
    rw [List.getElem_of_eq hwires hj, List.getElem_map]

/-- The conditions of `open_fam`, decided by the kernel. -/
def OpenFam (X : Diagram) (c : DChain) (F : FamDiagram) (xs : List ℕ) : Prop :=
  X.OpenFit c ∧ FoldOK (X.hold c) c F ∧ F.ThinIds xs

/-- A chain with open ends equals its family diagram without the spiders on the ends. -/
theorem open_fam {X : Diagram} {c : DChain} {F : FamDiagram} {xs : List ℕ} (h : OpenFam X c F xs)
    {E : Env} (h0 : ∀ j, E.phase 0 j = 0) (k : ℕ) :
    DEqual E 1 (X.expandOpen c k) 1 ((F.famExpand k).thinAll xs) := by
  obtain ⟨ho, H, hx⟩ := h
  have g1 := good_chain ho.1 k
  have d1 := eval_dropEnds E h0 (X.held c) g1 (typed_chain ho.1 ho.2.1 k)
    (fun e he => (ho.2.2.2 e he).expand ho.1 k) ho.2.2.1
  have d2 := fam_thin H.fit H.typed hx E h0 k
  obtain ⟨ν, M⟩ := fold_matches ho.1 H k
  obtain ⟨f, R⟩ := exists_read H.fit k
  have ht := R.typed H.fit H.typed
  have hb : ((X.hold c).expandChain c k).bdims = (F.famExpand k).bdims := by
    unfold Diagram.bdims
    rw [(M ⟨id, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩).bnd, List.map_map]
    exact List.map_congr_left fun p hp => (M ⟨id, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩).portDim (List.mem_append_left _ hp)
  refine ⟨d1.bdims.trans (hb.trans d2.bdims.symm), fun σ hσ => ?_⟩
  have h1 : ((X.hold c).expandChain c k).InRange E σ := inRange_of d1 hσ
  have h2 : (F.famExpand k).InRange E σ := fun i hi => by
    have hl := congrArg List.length hb
    simp only [Diagram.bdims, List.length_map] at hl
    rw [← hb]
    exact h1 i (by omega)
  rw [one_mul, one_mul, d2.eval σ h2, ← (M E).eval ht σ]
  exact d1.eval σ h1

end ArchytasZX.Read
