/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdChainPow
import ArchytasZX.ChainOpen

/-!
# Chain boxes with links on the boundary

`eval_dropEnd`: a phaseless `1 -> 1` spider on the boundary taken away keeps the entry.
`eval_expandOpen`: the entry of `expandOpen` as the matrix power of the held box.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {X D : Diagram} {c : DChain}

/-- Both ends of each wire have one dimension index. -/
def Typed (X : Diagram) : Prop := ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2

instance (X : Diagram) : Decidable X.Typed := by unfold Typed; infer_instance

/-- `e` is the two legs of a phaseless `1 -> 1` spider or identity, `e.1` on the boundary. -/
def Held (X : Diagram) (e : Port × Port) : Prop :=
  (X.nodes.filter (fun n => decide (n.id = e.1.node)) =
      [⟨e.1.node, .Z, X.portDim e.1, 0, [X.portDim e.1], [X.portDim e.1]⟩] ∨
    X.nodes.filter (fun n => decide (n.id = e.1.node)) =
      [⟨e.1.node, .I, X.portDim e.1, 0, [X.portDim e.1], [X.portDim e.1]⟩]) ∧
  e.1 ∈ X.bnd ∧ e.1 = ⟨e.1.node, e.1.out, 0⟩ ∧ e.2 = ⟨e.1.node, !e.1.out, 0⟩

instance (X : Diagram) (e : Port × Port) : Decidable (X.Held e) := by unfold Held; infer_instance

theorem val_one_one (E : Env) (hφ : ∀ j, E.phase 0 j = 0) {kd : Kind} (hk : kd = .Z ∨ kd = .I)
    (d u v : ℕ) (hu : u < E.dimv d) :
    val E id ⟨kd, [u], [v], d, 0⟩ = if u = v then 1 else 0 := by
  have h : val E id ⟨.I, [u], [v], d, 0⟩ = if u = v then 1 else 0 := by
    rw [val_ident]
    by_cases h : u = v
    · subst h; simp [tI, hu]
    · simp [tI, h]
  rcases hk with rfl | rfl
  · rw [← h]
    exact ChainNode.val_z11 E id u v d hφ
  · exact h

theorem portDim_drop (x : ℕ) {p : Port} (hp : p.node ≠ x) {Y : Diagram}
    (hY : Y.nodes = X.nodes.filter fun n => !decide (n.id = x)) : Y.portDim p = X.portDim p := by
  unfold portDim
  rw [hY, List.find?_filter]
  rw [show (fun n : DNode => decide ((!decide (n.id = x)) = true ∧ decide (n.id = p.node) = true)) =
    fun n => decide (n.id = p.node) from funext fun n => by
      by_cases h : n.id = p.node <;> simp [h, hp]]

/-- What one drop keeps. -/
structure Drop (E : Env) (X Y : Diagram) : Prop where
  good : Y.Good
  typed : Y.Typed
  bdims : Y.bdims = X.bdims
  eval : ∀ σ, X.InRange E σ → Y.eval E σ = X.eval E σ

theorem eval_dropEnd (hX : X.Good) (ht : X.Typed) {e : Port × Port} (he : X.Held e) (E : Env)
    (hφ : ∀ j, E.phase 0 j = 0) : Drop E X (X.dropEnd e) := by
  cases hp : X.partner e.2 with
  | none =>
    have : X.dropEnd e = X := by unfold dropEnd; rw [hp]
    rw [this]
    exact ⟨hX, ht, rfl, fun _ _ => rfl⟩
  | some P =>
    obtain ⟨hnode, heb, he1, he2⟩ := he
    set x := e.1.node with hx
    set d := X.portDim e.1 with hd
    obtain ⟨kd, hkd, hf⟩ : ∃ kd : Kind, (kd = .Z ∨ kd = .I) ∧
        X.nodes.filter (fun n => decide (n.id = x)) = [⟨x, kd, d, 0, [d], [d]⟩] :=
      hnode.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
    set sp : DNode := ⟨x, kd, d, 0, [d], [d]⟩
    set Y := X.dropEnd e
    have yN : Y.nodes = X.nodes.filter fun n => !decide (n.id = x) := dropEnd_nodes hp
    have yB : Y.bnd = X.bnd.map fun r => if r = e.1 then P else r := dropEnd_bnd hp
    have hN : X.nodes.Perm (sp :: Y.nodes) := by
      have := List.filter_append_perm (fun n : DNode => decide (n.id = x)) X.nodes
      rw [hf, ← yN] at this
      exact this.symm
    obtain ⟨w, hw, hwe⟩ := partner_mem hp
    have hwt : w.1 = e.2 ∨ w.2 = e.2 := hwe.imp (·.1) (·.1)
    have hwP : w.1 = P ∨ w.2 = P := hwe.symm.imp (·.2) (·.2)
    have one : ∀ (q : Port), ∀ v ∈ X.wires, ∀ v' ∈ X.wires, (v.1 = q ∨ v.2 = q) →
        (v'.1 = q ∨ v'.2 = q) → v = v' := by
      intro q v hv v' hv' h h'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv'
      have h1 := DBridge.locate_wire X hX.nodup i hi q h
      rw [DBridge.locate_wire X hX.nodup j hj q h'] at h1
      have : j = i := by simpa using h1
      subst this
      rfl
    have nb : ∀ v ∈ X.wires, ∀ q ∈ X.bnd, v.1 ≠ q ∧ v.2 ≠ q := by
      intro v hv q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      have h2 := DBridge.locate_bnd X hX.nodup j hj
      constructor <;> intro h
      · have h1 := DBridge.locate_wire X hX.nodup i hi _ (.inl h)
        rw [h2] at h1
        simp at h1
      · have h1 := DBridge.locate_wire X hX.nodup i hi _ (.inr h)
        rw [h2] at h1
        simp at h1
    have yW : Y.wires = X.wires.erase w := by
      rw [hX.wires_nodup.erase_eq_filter]
      refine (dropEnd_wires hp).trans (List.filter_congr fun v hv => ?_)
      by_cases h : v = w
      · subst h; simp [hwt]
      · have : ¬ (v.1 = e.2 ∨ v.2 = e.2) := fun h' => h (one e.2 v hv w hw h' hwt)
        simp [this, h]
    have hW : X.wires.Perm (w :: Y.wires) := yW ▸ List.perm_cons_erase hw
    have hww : w.1 ≠ w.2 := by
      have := hX.nodup
      unfold DBridge.ends at this
      have := (List.nodup_flatMap.1 (List.nodup_append.1 this).2.1).1 w hw
      simpa using this
    have hP2 : P ≠ e.2 := by
      rcases hwe with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
      exacts [hww.symm, hww]
    have legx : ∀ p ∈ X.legs, p.node = x → p = e.1 ∨ p = e.2 := by
      intro p hp' hpx
      obtain ⟨n, hn, hpn⟩ := List.mem_flatMap.1 hp'
      have hnx : n.id = x := by
        rcases List.mem_append.1 hpn with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;>
          exact hpx
      have : n = sp := by
        have : n ∈ X.nodes.filter fun n => decide (n.id = x) := List.mem_filter.2 ⟨hn, by simpa⟩
        rw [hf] at this
        exact List.mem_singleton.1 this
      subst this
      have hpp : p = ⟨x, true, 0⟩ ∨ p = ⟨x, false, 0⟩ := by
        simpa [DNode.legs, sp] using hpn
      cases ho : e.1.out <;> rw [ho] at he1 he2 <;> rcases hpp with rfl | rfl
      exacts [.inr he2.symm, .inl he1.symm, .inl he1.symm, .inr he2.symm]
    have legs_of : ∀ {p : Port}, (p ∈ X.bnd ∨ ∃ v ∈ X.wires, v.1 = p ∨ v.2 = p) → p ∈ X.legs :=
      fun h => hX.2.mem_iff.1 (mem_ends.2 h)
    have hPx : P.node ≠ x := fun h => by
      rcases legx P (legs_of (.inr ⟨w, hw, hwP⟩)) h with h | h
      · rcases hwP with h' | h'
        · exact (nb w hw _ heb).1 (h'.trans h)
        · exact (nb w hw _ heb).2 (h'.trans h)
      · exact hP2 h
    have hPd : X.portDim P = d := by
      have h2 : X.portDim e.2 = d := by
        have hsp : sp ∈ X.nodes := hN.mem_iff.2 List.mem_cons_self
        rw [he2]
        refine (portDim_leg hX.1 hsp _ 0).trans ?_
        split_ifs <;> rfl
      have := ht w hw
      rcases hwe with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this
      exacts [this.symm.trans h2, this.trans h2]
    have yP : ∀ p : Port, p.node ≠ x → Y.portDim p = X.portDim p := fun p h => portDim_drop x h yN
    have hbx : ∀ r ∈ X.bnd, r ≠ e.1 → r.node ≠ x := fun r hr h1 h => by
      rcases legx r (legs_of (.inl hr)) h with h | h
      · exact h1 h
      · rcases hwt with h' | h'
        · exact (nb w hw r hr).1 (h'.trans h.symm)
        · exact (nb w hw r hr).2 (h'.trans h.symm)
    have yL : Y.legs.length + 2 = X.legs.length := by
      unfold legs
      rw [(hN.flatMap_right _).length_eq]
      simp only [List.flatMap_cons, List.length_append, DNode.legs, sp, List.length_map,
        List.length_range, List.length_singleton]
      omega
    have gY : Y.Good := by
      refine good_of_count ?_ (fun p hp' => ?_) ?_
      · have := (hN.map (·.id)).nodup_iff.1 hX.1
        rw [List.map_cons, List.nodup_cons] at this
        exact this.2
      · obtain ⟨n, hn, hpn⟩ := List.mem_flatMap.1 hp'
        have hn' := yN ▸ hn
        have hpx : p.node ≠ x := by
          have h1 : n.id ≠ x := by simpa using (List.mem_filter.1 hn').2
          rcases List.mem_append.1 hpn with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h <;>
            exact h1
        have p1 : p ≠ e.1 := fun h => hpx (h ▸ rfl)
        have p2 : p ≠ e.2 := fun h => hpx (by rw [h, he2])
        have hpX : p ∈ X.legs := List.mem_flatMap.2 ⟨n, (List.mem_filter.1 hn').1, hpn⟩
        rw [mem_ends, yB]
        rcases mem_ends.1 (hX.2.mem_iff.2 hpX) with h | ⟨v, hv, h⟩
        · exact .inl (List.mem_map.2 ⟨p, h, ite_eq_right p1⟩)
        · by_cases hvw : v = w
          · subst hvw
            refine .inl (List.mem_map.2 ⟨e.1, heb, (ite_eq_left rfl).trans ?_⟩)
            rcases hwe with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
            · exact absurd (h.symm.trans a) p2
            · exact b.symm.trans h
            · exact b.symm.trans h
            · exact absurd (h.symm.trans a) p2
          · exact .inr ⟨v, yW ▸ (List.mem_erase_of_ne hvw).2 hv, h⟩
      · have h1 := length_ends X
        rw [hX.2.length_eq, hW.length_eq, List.length_cons] at h1
        rw [yB, List.length_map]
        omega
    refine ⟨gY, fun v hv => ?_, ?_, fun σ hσ => ?_⟩
    · have hv' : v ∈ X.wires := List.mem_of_mem_erase (yW ▸ hv)
      have hvw : v ≠ w := fun h => by
        rw [yW, h] at hv
        exact (hX.wires_nodup.not_mem_erase) hv
      have hq : ∀ q, (v.1 = q ∨ v.2 = q) → q.node ≠ x := fun q hq h => by
        rcases legx q (legs_of (.inr ⟨v, hv', hq⟩)) h with rfl | rfl
        · rcases hq with h' | h'
          exacts [(nb v hv' _ heb).1 h', (nb v hv' _ heb).2 h']
        · exact hvw (one _ v hv' w hw hq hwt)
      rw [yP _ (hq _ (.inl rfl)), yP _ (hq _ (.inr rfl)), ht v hv']
    · unfold bdims
      rw [yB, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      simp only [Function.comp_apply]
      split_ifs with h
      · rw [yP P hPx, hPd, h]
      · exact yP r (hbx r hr h)
    · obtain ⟨i0, hi0, e0⟩ := List.mem_iff_getElem.1 heb
      have hr : σ i0 < E.dimv d := by
        have := hσ i0 hi0
        rwa [show X.bdims.getD i0 0 = d by
          simp [bdims, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, e0, hd]] at this
      have hwd : X.portDim w.1 = d := by
        rcases hwP with h | h
        · rw [h, hPd]
        · rw [ht w hw, h, hPd]
      let en : Option (Fin Y.wires.length) → Port × Port := fun i => i.elim w fun j => Y.wires[j]
      let b : Option (Fin Y.wires.length) → ℕ := fun i =>
        i.elim (E.dimv d) fun j => E.dimv (Y.wireDim j)
      have key : X.eval E σ = ∑ y : (i : Option (Fin Y.wires.length)) → Fin (b i),
          if (y none : ℕ) = σ i0 then Y.prodAt E σ (ext0 fun j => (y (some j) : ℕ)) else 0 := by
        refine eval_index hX E en ?_ (fun v => ?_) b (fun i => ?_) σ _ fun y g hg hb => ?_
        · rw [hW.length_eq]
          simp
        · rw [hW.mem_iff, List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact ⟨none, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
              exact ⟨some ⟨j, hj⟩, rfl⟩
          · rintro ⟨_ | j, rfl⟩
            exacts [.inl rfl, .inr (List.getElem_mem j.2)]
        · cases i with
          | none => exact congrArg E.dimv hwd
          | some j =>
            show E.dimv (X.portDim Y.wires[j].1) = E.dimv (Y.wireDim j)
            rw [wireDim_at j.2]
            refine congrArg E.dimv (yP _ fun h => ?_).symm
            have hv : Y.wires[j] ∈ Y.wires := List.getElem_mem j.2
            have hv' : Y.wires[j] ∈ X.wires := hW.mem_iff.2 (List.mem_cons_of_mem _ hv)
            rcases legx _ (legs_of (.inr ⟨_, hv', .inl rfl⟩)) h with h | h
            · exact (nb _ hv' _ heb).1 h
            · have := one _ _ hv' w hw (.inl h) hwt
              rw [this, yW] at hv
              exact hX.wires_nodup.not_mem_erase hv
        · have g1 : g e.1 = σ i0 := by rw [← e0]; exact hb i0 hi0
          have gw := hg none
          have g2 : g e.2 = y none := by
            rcases hwt with h | h <;> rw [← h]
            exacts [gw.1, gw.2]
          have gP : g P = y none := by
            rcases hwP with h | h <;> rw [← h]
            exacts [gw.1, gw.2]
          rw [(hN.map _).prod_eq, List.map_cons, List.prod_cons]
          have hs : val E id (sp.node g) = if (y none : ℕ) = σ i0 then 1 else 0 := by
            have hy : (y none : ℕ) < E.dimv d := (y none).2
            cases ho : e.1.out <;> rw [ho] at he1 he2
            · rw [show sp.node g = ⟨kd, [g e.2], [g e.1], d, 0⟩ by rw [he1, he2]; rfl, g1, g2]
              exact val_one_one E hφ hkd d _ _ hy
            · rw [show sp.node g = ⟨kd, [g e.1], [g e.2], d, 0⟩ by rw [he1, he2]; rfl, g1, g2,
                val_one_one E hφ hkd d _ _ hr]
              simp only [eq_comm]
          rw [hs]
          split_ifs with h
          · rw [one_mul]
            refine prod_eq_prodAt gY E g _ _ (fun i hi => ?_) fun j hj => ?_
            · have hi' : i < X.bnd.length := by simpa [yB] using hi
              simp only [yB, List.getElem_map]
              split_ifs with h'
              · rw [gP, h, ← g1, ← h']
                exact hb i hi'
              · exact hb i hi'
            · have := hg (some ⟨j, hj⟩)
              simpa [en, ext0, hj] using this
          · rw [zero_mul]
      rw [key, ← (Equiv.piOptionEquivProd (β := fun i => Fin (b i))).symm.sum_comp,
        Fintype.sum_prod_type, Finset.sum_eq_single (⟨σ i0, hr⟩ : Fin (b none))]
      · rw [eval_prodAt]
        refine Finset.sum_congr rfl fun y _ => ?_
        exact (ite_eq_left (show σ i0 = σ i0 from rfl)).symm
      · intro v _ hv
        exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hv (Fin.ext h)
      · exact fun h => absurd (Finset.mem_univ _) h

theorem Held.keep {e e' : Port × Port} (h : X.Held e') (hne : e'.1.node ≠ e.1.node) :
    (X.dropEnd e).Held e' := by
  cases hp : X.partner e.2 with
  | none => unfold dropEnd; rw [hp]; exact h
  | some P =>
    have hf : (X.dropEnd e).nodes.filter (fun n => decide (n.id = e'.1.node)) =
        X.nodes.filter (fun n => decide (n.id = e'.1.node)) := by
      rw [dropEnd_nodes hp, List.filter_filter]
      refine List.filter_congr fun n _ => ?_
      by_cases hn : n.id = e'.1.node
      · simp [hn, hne]
      · simp [hn]
    refine ⟨by rw [hf, portDim_drop _ hne (dropEnd_nodes hp)]; exact h.1, ?_, h.2.2⟩
    rw [dropEnd_bnd hp]
    exact List.mem_map.2 ⟨e'.1, h.2.1, ite_eq_right fun he => hne (congrArg Port.node he)⟩

theorem eval_dropEnds (E : Env) (hφ : ∀ j, E.phase 0 j = 0) : ∀ (es : List (Port × Port))
    {X : Diagram}, X.Good → X.Typed → (∀ e ∈ es, X.Held e) → (es.map (·.1.node)).Nodup →
      Drop E X (X.dropEnds es)
  | [], X, hX, ht, _, _ => ⟨hX, ht, rfl, fun _ _ => rfl⟩
  | e :: es, X, hX, ht, he, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 := eval_dropEnd hX ht (he e List.mem_cons_self) E hφ
    have h2 := eval_dropEnds E hφ es h1.good h1.typed (fun e' he' =>
      (he e' (List.mem_cons_of_mem _ he')).keep fun hh =>
        hn.1 (List.mem_map.2 ⟨e', he', hh⟩)) hn.2
    refine ⟨h2.good, h2.typed, h2.bdims.trans h1.bdims, fun σ hσ => ?_⟩
    refine (h2.eval σ fun i hi => ?_).trans (h1.eval σ hσ)
    rw [h1.bdims]
    refine hσ i ?_
    have := congrArg List.length h1.bdims
    simp only [bdims, List.length_map] at this
    omega

theorem typed_chain (h : D.ChainFit c) (ht : D.Typed) (k : ℕ) : (D.expandChain c k).Typed := by
  intro w hw
  obtain ⟨i, rfl⟩ := (mem_chainWires h k w).1 hw
  have sub : ∀ v ∈ (D.chainBase c).wires, v ∈ D.wires := fun v hv => (List.mem_filter.1 hv).1
  rcases i with (⟨j, hj⟩ | ⟨⟨j, hj⟩, ⟨v, hv⟩⟩) | ⟨⟨t, htk⟩, i⟩
  · have hm := List.getElem_mem hj
    simp only [chainEnds, Fin.getElem_fin]
    rw [chain_portDim_frame h k (h.legs_frame (.inr ⟨_, hm, .inl rfl⟩)),
      chain_portDim_frame h k (h.legs_frame (.inr ⟨_, hm, .inr rfl⟩))]
    exact ht _ (sub _ (List.mem_filter.1 hm).1)
  · have hm := List.getElem_mem hv
    simp only [chainEnds, Fin.getElem_fin]
    rw [chain_portDim_body h hj (h.legs_body (.inr ⟨_, hm, .inl rfl⟩)),
      chain_portDim_body h hj (h.legs_body (.inr ⟨_, hm, .inr rfl⟩))]
    exact ht _ (sub _ (List.mem_filter.1 hm).1)
  · have hl : c.links[i] ∈ c.links := List.getElem_mem i.2
    obtain ⟨p1, -, h1, h2⟩ := h.2.2.2.2.2.2 _ hl
    have h3 : D.portDim (D.linkOut c.links[i]) = D.portDim c.links[i].1 := by
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 p1
      unfold linkOut
      rw [hP, Option.getD_some]
      obtain ⟨v, hv, h | h⟩ := partner_mem hP
      · rw [← h.1, ← h.2, ht v hv]
      · rw [← h.1, ← h.2, ht v hv]
    have e : ∀ s : Port × Port → Port, s ∈ [D.linkIn, D.linkOut] →
        (D.expandChain c k).portDim (s c.links[i]) = D.portDim (s c.links[i]) := by
      intro s hs
      refine chain_portDim_frame h k (h.legs_frame (.inl ?_))
      rw [frame_bnd]
      refine List.mem_append_right _ (List.mem_append.2 ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [.inl (List.mem_map_of_mem hl), .inr (List.mem_map_of_mem hl)]
    have hs : (D.expandChain c k).portDim (D.linkAt c k c.links[i] t).1 =
        D.portDim c.links[i].2 := by
      simp only [linkAt]
      split_ifs with h0
      · exact (e D.linkIn (by simp)).trans h2
      · exact (chain_portDim_body h (by omega) (h.legs_body (.inl
          (List.mem_append_left _ (List.mem_map_of_mem hl))))).trans h1
    refine hs.trans ?_
    show _ = (D.expandChain c k).portDim (D.linkAt c k c.links[i] t).2
    simp only [linkAt]
    split_ifs with h0
    · exact ((e D.linkOut (by simp)).trans (h3.trans h1)).symm
    · exact (chain_portDim_body h (by omega) (h.legs_body (.inl
        (List.mem_append_right _ (List.mem_map_of_mem hl))))).symm

/-- The held box fits, its wires join equal dimensions, and each held spider is one. -/
def OpenFit (D : Diagram) (c : DChain) : Prop :=
  (D.hold c).ChainFit c ∧ (D.hold c).Typed ∧ ((D.held c).map (·.1.node)).Nodup ∧
    ∀ e ∈ D.held c, (D.hold c).Held e

instance (D : Diagram) (c : DChain) : Decidable (D.OpenFit c) := by
  unfold OpenFit; infer_instance

theorem Held.expand (h : D.ChainFit c) {e : Port × Port} (he : D.Held e) (k : ℕ) :
    (D.expandChain c k).Held e := by
  have hx : e.1.node ∉ c.box.nodes := h.2.2.1 _ he.2.1
  have hd : (D.expandChain c k).portDim e.1 = D.portDim e.1 :=
    chain_portDim_frame h k (h.legs_frame (.inl (by
      rw [frame_bnd]; exact List.mem_append_left _ he.2.1)))
  have hfr : (D.frame c).nodes.filter (fun n => decide (n.id = e.1.node)) =
      D.nodes.filter fun n => decide (n.id = e.1.node) := by
    unfold frame
    rw [List.filter_filter]
    refine List.filter_congr fun n _ => ?_
    by_cases hn : n.id = e.1.node <;> simp [hn, hx]
  have hf : ∀ m, D.nodes.filter (fun n => decide (n.id = e.1.node)) = [m] →
      (D.expandChain c k).nodes.filter (fun n => decide (n.id = e.1.node)) = [m] := by
    intro m hm
    have hp := (chainNodes_perm h.closed k).filter fun n => decide (n.id = e.1.node)
    have h0 : ((List.range k).flatMap fun j => (D.body c).nodes.map (D.cpNodeAt c j)).filter
        (fun n => decide (n.id = e.1.node)) = [] := by
      refine List.filter_eq_nil_iff.2 fun y hy => ?_
      obtain ⟨j, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
      have h1 : m ∈ D.nodes.filter fun n => decide (n.id = e.1.node) := by rw [hm]; simp
      obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
      have h4 := lt_fresh D (List.mem_map_of_mem h2)
      have h5 := fresh_le_cpId D c.box j n.id
      simp only [decide_eq_true_eq] at h3 ⊢
      show D.cpId c.box j n.id ≠ e.1.node
      omega
    rw [List.filter_append, hfr, hm, h0, List.append_nil] at hp
    exact List.perm_singleton.1 hp
  refine ⟨?_, by rw [h.closed.bnd_expand k]; exact he.2.1, he.2.2⟩
  rw [hd]
  exact he.1.imp (hf _) (hf _)

/-- The expansion keeps the slots' dimensions, slot `i` at place `i`. -/
theorem bdims_expandOpen (h : D.OpenFit c) (E : Env) (hφ : ∀ j, E.phase 0 j = 0) (k : ℕ) :
    (D.expandOpen c k).bdims = ((D.hold c).expandChain c k).bdims :=
  (eval_dropEnds E hφ (D.held c) (good_chain h.1 k) (typed_chain h.1 h.2.1 k)
    (fun e he => (h.2.2.2 e he).expand h.1 k) h.2.2.1).bdims

/-- The entry of a chain with open links: the matrix power of the held box. -/
theorem eval_expandOpen (h : D.OpenFit c) (E : Env) (hφ : ∀ j, E.phase 0 j = 0) (σ : ℕ → ℕ)
    (k : ℕ) (hσ : (D.expandOpen c k).InRange E σ) : (D.expandOpen c k).eval E σ =
      Matrix.trace ((D.hold c).frameMat E c σ * (D.hold c).copyMat E c ^ k) := by
  have hd := eval_dropEnds E hφ (D.held c) (good_chain h.1 k) (typed_chain h.1 h.2.1 k)
    (fun e he => (h.2.2.2 e he).expand h.1 k) h.2.2.1
  rw [← eval_expandChain h.1]
  refine hd.eval σ fun i hi => ?_
  have hb : (D.expandOpen c k).bdims = ((D.hold c).expandChain c k).bdims := hd.bdims
  rw [← hb]
  refine hσ i ?_
  have := congrArg List.length hb
  simp only [bdims, List.length_map] at this
  omega

/-- The start of `ChainNode`, a chain box with a second wire per copy: `k + 1` wires side by side. -/
theorem eval_wires (E : Env) (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) (k : ℕ)
    (σ : ℕ → ℕ) (hσ : (ChainNode.L.expandOpen ChainNode.cL k).InRange E σ) :
    (ChainNode.L.expandOpen ChainNode.cL k).eval E σ =
      if σ k = σ (k + 1) ∧ ∀ j < k, σ j = σ (k + 2 + j) then 1 else 0 := by
  have h := ChainNode.cyclic_every_diagrams E hE hφ k
  rw [ChainNode.expandR] at h
  have hb : (ChainNode.closedR k).bdims.length = 2 * k + 2 := by simp [bdims, ChainNode.bnd_closedR]
  have hr : ∀ i < k + 1, σ i < E.dimv 0 := fun i hi => by
    have hl := congrArg List.length h.1
    rw [hb] at hl
    have h1 := hσ i (by rw [bdims, List.length_map] at hl; omega)
    simp only [h.1] at h1
    have h2 : (ChainNode.closedR k).bdims[i]'(by omega) = 0 := by
      simp only [bdims, List.getElem_map]
      exact portDim_of_legsZero (ChainNode.zeroR k) _
    rwa [List.getD_eq_getElem _ _ (by omega), h2] at h1
  have hv : ∀ τ i, i < 2 * k + 2 → (ChainNode.closedR k).value σ τ (ChainNode.bR k i) = σ i :=
    fun τ i hi => by simp [value, ChainNode.locateR k i hi]
  have e := h.2 σ hσ
  rw [one_mul, one_mul] at e
  rw [e, eval_prodAt]
  have hu : ∀ τ, (ChainNode.closedR k).prodAt E σ τ =
      if σ k = σ (k + 1) ∧ ∀ j < k, σ j = σ (k + 2 + j) then 1 else 0 := by
    intro τ
    have v0 := hv τ k (by omega)
    have v1 := hv τ (k + 1) (by omega)
    simp only [ChainNode.bR, lt_irrefl, ite_false, ite_true, show ¬k + 1 < k by omega,
      show k + 1 ≠ k by omega] at v0 v1
    have hj : ∀ j < k, val E id (DNode.node ⟨2 + j, .Z, 0, 0, [0], [0]⟩
        ((ChainNode.closedR k).value σ τ)) = if σ j = σ (k + 2 + j) then 1 else 0 := fun j hj => by
      have a := hv τ j (by omega)
      have b := hv τ (k + 2 + j) (by omega)
      simp only [ChainNode.bR, hj, ite_true] at a
      simp only [ChainNode.bR, show ¬k + 2 + j < k by omega, show k + 2 + j ≠ k by omega,
        show k + 2 + j ≠ k + 1 by omega, show k + 2 + j - (k + 2) = j by omega, ite_false] at b
      rw [← a, ← b]
      exact val_one_one E hφ (.inl rfl) 0 _ _ (by
        show (ChainNode.closedR k).value σ τ ⟨2 + j, true, 0⟩ < _
        rw [a]; exact hr j (by omega))
    have hP : (ChainNode.closedR k).prodAt E σ τ =
        val E id (DNode.node ⟨0, .Z, 0, 0, [0], [0]⟩ ((ChainNode.closedR k).value σ τ)) *
          ((List.range k).map fun j => val E id (DNode.node ⟨2 + j, .Z, 0, 0, [0], [0]⟩
            ((ChainNode.closedR k).value σ τ))).prod := by
      unfold prodAt
      show (List.map _ (_ :: List.map _ _)).prod = _
      rw [List.map_cons, List.prod_cons, List.map_map]
      rfl
    rw [hP, List.map_congr_left fun j h => hj j (List.mem_range.1 h)]
    have h0 : val E id (DNode.node ⟨0, .Z, 0, 0, [0], [0]⟩ ((ChainNode.closedR k).value σ τ)) =
        if σ k = σ (k + 1) then 1 else 0 := by
      rw [← v0, ← v1]
      exact val_one_one E hφ (.inl rfl) 0 _ _ (by
        show (ChainNode.closedR k).value σ τ ⟨0, true, 0⟩ < _
        rw [v0]; exact hr k (by omega))
    refine (congrArg (· * _) h0).trans ?_
    by_cases hk : σ k = σ (k + 1)
    · by_cases ha : ∀ j < k, σ j = σ (k + 2 + j)
      · rw [ite_eq_left hk, ite_eq_left ⟨hk, ha⟩, one_mul]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact ite_eq_left (ha j (List.mem_range.1 hj))
      · rw [ite_eq_left hk, one_mul, ite_eq_right fun hh : _ ∧ _ => ha hh.2]
        push Not at ha
        obtain ⟨j, hj, hne⟩ := ha
        refine List.prod_eq_zero ?_
        exact List.mem_map.2 ⟨j, List.mem_range.2 hj, ite_eq_right hne⟩
    · rw [ite_eq_right hk, zero_mul, ite_eq_right fun hh : _ ∧ _ => hk hh.1]
  have : IsEmpty (Fin (ChainNode.closedR k).wires.length) := Fin.isEmpty
  exact (Fintype.sum_unique _).trans (hu _)

end Diagram

end ArchytasZX
