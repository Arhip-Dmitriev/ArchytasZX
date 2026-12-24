/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Digits
import ArchytasZX.BridgeRuns
import ArchytasZX.NetRelabel

/-!
# A read text against an exported diagram

`Matches.eval`: a diagram whose nodes are those of `D` renamed by `ν`, whose dimensions and
phases have the same values and whose wires are `D`'s in the order `π`, either way round, has `D`'s tensor.
-/

namespace ArchytasZX.Read

open DBridge

instance : Inhabited Port := ⟨⟨0, true, 0⟩⟩

/-! ## Packed tables -/

inductive Tr
  | l (v : ℕ)
  | n (a b : Tr)

noncomputable def Tr.at (t : Tr) : ℕ → ℕ :=
  Tr.rec (fun v _ => v) (fun _ _ x y i => Bool.rec (y (Nat.div i 2)) (x (Nat.div i 2))
    (Nat.beq (Nat.mod i 2) 0)) t

/-- Entry `j` of width `w`, 64 a leaf. -/
noncomputable def acc (t : Tr) (w j : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (t.at (Nat.div j 64)) (Nat.mul w (Nat.mod j 64))) (2 ^ w)

/-! ## The match -/

def renP (ν : ℕ → ℕ) (p : Port) : Port := ⟨ν p.node, p.out, p.pos⟩

def swapIf (b : Bool) (w : Port × Port) : Port × Port := if b then (w.2, w.1) else w

/-- The phase index of `m` in `E'` and of `n` in `E` read alike, by the kind. -/
def PhR (E' E : Env) (m n : DNode) : Prop :=
  match n.kind with
  | .Z | .X => ∀ k < E.dimv n.dim, ex (E'.phase m.ph k) = ex (E.phase n.ph k)
  | .ZW => ∀ k < E.dimv n.dim, E'.coef m.ph k = E.coef n.ph k
  | .B | .S => E'.dimv m.ph = E.dimv n.ph
  | .F | .T | .Ti | .W => True
  | _ => False

/-- The node `m` over `E'` is the node `n` over `E` renamed. -/
structure NodeR (ν : ℕ → ℕ) (E' E : Env) (m n : DNode) : Prop where
  id : m.id = ν n.id
  kind : m.kind = n.kind
  dim : E'.dimv m.dim = E.dimv n.dim
  outs : m.outs.map E'.dimv = n.outs.map E.dimv
  ins : m.ins.map E'.dimv = n.ins.map E.dimv
  ph : PhR E' E m n

theorem NodeR.lens {ν : ℕ → ℕ} {E' E : Env} {m n : DNode} (h : NodeR ν E' E m n) :
    m.outs.length = n.outs.length ∧ m.ins.length = n.ins.length := by
  have ho := congrArg List.length h.outs
  have hi := congrArg List.length h.ins
  simp only [List.length_map] at ho hi
  exact ⟨ho, hi⟩

theorem val_rel {f : ℕ → ℕ} {E' E : Env} {m n : DNode} (h : NodeR f E' E m n) (ν : ℕ → ℕ)
    (o i : List ℕ) : val E' ν ⟨m.kind, o, i, m.dim, m.ph⟩ = val E ν ⟨n.kind, o, i, n.dim, n.ph⟩ := by
  have hd := h.dim
  have hk := h.kind
  have hp := h.ph
  obtain ⟨a, k, d, p, os, is⟩ := n
  obtain ⟨a', k', d', p', os', is'⟩ := m
  simp only at hd hk
  subst hk
  simp only [PhR] at hp
  have hZ : ∀ {φ ψ : ℕ → ℝ} (_ : ∀ k < E.dimv d, ex (φ k) = ex (ψ k)) (vs : List ℕ),
      tZ (E.dimv d) φ vs = tZ (E.dimv d) ψ vs := fun h vs =>
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
  have hX : ∀ {φ ψ : ℕ → ℝ} (_ : ∀ k < E.dimv d, ex (φ k) = ex (ψ k)) (os is : List ℕ),
      tX (E.dimv d) φ os is = tX (E.dimv d) ψ os is := fun h vs ws =>
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
  have hW : ∀ {φ ψ : ℕ → ℂ} (_ : ∀ k < E.dimv d, φ k = ψ k) (vs : List ℕ),
      tZw (E.dimv d) φ vs = tZw (E.dimv d) ψ vs := fun h vs =>
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
  generalize ho : o.map ν = o'
  generalize hi : i.map ν = i'
  cases k' <;> simp only at hp
  case Z => simp only [val, hd, ho, hi]; exact hZ hp _
  case X => simp only [val, hd, ho, hi]; exact hX hp _ _
  case ZW => simp only [val, hd, ho, hi]; exact hW hp _
  all_goals
    simp only [val, ho, hi]
    try rw [hd]
    try rw [hp]
    try (rcases o' with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rcases i' with _ | ⟨a', _ | ⟨b', _ | _⟩⟩ <;>
      simp_all)

theorem val_match {E' E : Env} {ν : ℕ → ℕ} {m n : DNode} (h : NodeR ν E' E m n)
    (f g : Port → ℕ) (hf : ∀ o k, k < (if o then n.outs.length else n.ins.length) →
      f ⟨m.id, o, k⟩ = g ⟨n.id, o, k⟩) :
    val E' id (m.node f) = val E id (n.node g) := by
  rw [show n.node g = ⟨n.kind, (m.node f).outs, (m.node f).ins, n.dim, n.ph⟩ by
    simp only [DNode.node, h.lens.1, h.lens.2]
    congr 1
    · exact List.map_congr_left fun k hk => (hf true k (by simpa using hk)).symm
    · exact List.map_congr_left fun k hk => (hf false k (by simpa using hk)).symm]
  exact val_rel h id _ _

theorem getD_rel {f g : ℕ → ℕ} {a b : List ℕ} (h : a.map f = b.map g) {k : ℕ} (hk : k < b.length) :
    f (a.getD k 0) = g (b.getD k 0) := by
  have hl : a.length = b.length := by simpa using congrArg List.length h
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hl ▸ hk),
    Option.map_some, Option.some.injEq] at this
  rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hl ▸ hk)]

/-- Legs on wires or the boundary, once each. -/
structure Wired (D : Diagram) : Prop where
  ids : (D.nodes.map (·.id)).Nodup
  nodup : (ends D).Nodup
  legs : ∀ p, p ∈ ends D ↔ p ∈ D.nodes.flatMap DNode.legs

theorem mem_ends_of_locate {D : Diagram} {p : Port} (h : (D.locate p).isSome) : p ∈ ends D := by
  unfold Diagram.locate at h
  unfold ends
  split at h
  · next i hi =>
    obtain ⟨hl, e, -⟩ := List.idxOf?_eq_some_iff.1 hi
    exact List.mem_append_left _ (e ▸ List.getElem_mem hl)
  · rw [Option.isSome_map] at h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hl, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hl, ?_⟩)
    simp only [decide_eq_true_eq] at e
    rcases e with e | e <;> simp [e]

theorem mem_legs {D : Diagram} {p : Port} : p ∈ D.nodes.flatMap DNode.legs ↔
    ∃ n ∈ D.nodes, p.node = n.id ∧ p.pos < (if p.out then n.outs.length else n.ins.length) := by
  simp only [List.mem_flatMap, DNode.legs, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩⟩ <;> exact ⟨n, hn, rfl, by simpa using hk⟩
  · rintro ⟨n, hn, e, h⟩
    obtain ⟨a, o, k⟩ := p
    subst e
    cases o
    · exact ⟨n, hn, .inr ⟨k, by simpa using h, rfl⟩⟩
    · exact ⟨n, hn, .inl ⟨k, by simpa using h, rfl⟩⟩

theorem wired_of_check {D : Diagram} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true)
    (hid : (D.nodes.map (·.id)).Nodup)
    (hcnt : (D.nodes.map fun n => n.outs.length + n.ins.length).sum = (ends D).length) :
    Wired D := by
  have hsub : D.nodes.flatMap DNode.legs ⊆ ends D := by
    intro p hp
    obtain ⟨n, hn, e, hk⟩ := mem_legs.1 hp
    simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    have h2 := hc.1.1.1.2 n hn
    have : D.okPort p = true := by
      obtain ⟨a, o, k⟩ := p
      subst e
      cases o
      · exact h2.2 k (by simpa using hk)
      · exact h2.1 k (by simpa using hk)
    apply mem_ends_of_locate
    unfold Diagram.okPort at this
    split at this <;> simp_all
  have hp : (D.nodes.flatMap DNode.legs).Perm (ends D) :=
    ((legs_nodup D hid).subperm hsub).perm_of_length_le (by
      rw [← hcnt, List.length_flatMap]; simp [DNode.legs])
  exact ⟨hid, ends_nodup D hid hsub hcnt, fun p => (hp.mem_iff).symm⟩

section
variable {E' E : Env} {X D : Diagram} {ν π : ℕ → ℕ} {sw : ℕ → Bool}

/-- `X` is `D` renamed by `ν`, its wire `j` being `D`'s wire `π j`, turned where `sw j`. -/
structure Matches (E' : Env) (X : Diagram) (E : Env) (D : Diagram) (ν π : ℕ → ℕ) (sw : ℕ → Bool) : Prop where
  wired : Wired D
  inj : ∀ a ∈ D.nodes, ∀ b ∈ D.nodes, ν a.id = ν b.id → a.id = b.id
  nodes : List.Forall₂ (NodeR ν E' E) X.nodes D.nodes
  outs : X.outs = D.outs.map (renP ν)
  ins : X.ins = D.ins.map (renP ν)
  len : X.wires.length = D.wires.length
  lt : ∀ j < D.wires.length, π j < D.wires.length
  pinj : ∀ i < D.wires.length, ∀ j < D.wires.length, π i = π j → i = j
  wire : ∀ j (h : j < X.wires.length) (h' : π j < D.wires.length),
    X.wires[j] = swapIf (sw j) (renP ν D.wires[π j].1, renP ν D.wires[π j].2)

variable (M : Matches E' X E D ν π sw)
include M

theorem Matches.renP_inj {p q : Port} (hp : p ∈ ends D) (hq : q ∈ ends D)
    (h : renP ν p = renP ν q) : p = q := by
  obtain ⟨n, hn, e, -⟩ := mem_legs.1 ((M.wired.legs p).1 hp)
  obtain ⟨m, hm, e', -⟩ := mem_legs.1 ((M.wired.legs q).1 hq)
  obtain ⟨a, o, k⟩ := p
  obtain ⟨b, o', k'⟩ := q
  simp only [renP, Port.mk.injEq] at h
  simp only at e e'
  subst e e'
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [M.inj n hn m hm h1]

theorem Matches.bnd : X.bnd = D.bnd.map (renP ν) := by
  simp [Diagram.bnd, M.outs, M.ins]

/-- The permutation on all of `ℕ`. -/
def ext (W : ℕ) (π : ℕ → ℕ) (j : ℕ) : ℕ := if j < W then π j else j

theorem Matches.ext_inj : Function.Injective (ext D.wires.length π) := by
  intro i j h
  unfold ext at h
  split_ifs at h with h1 h2 h2
  · exact M.pinj i h1 j h2 h
  · have := M.lt i h1; omega
  · have := M.lt j h2; omega
  · exact h

theorem Matches.ext_perm : ((List.range D.wires.length).map (ext D.wires.length π)).Perm
    (List.range D.wires.length) := by
  refine ((List.nodup_range.map M.ext_inj).subperm fun x hx => ?_).perm_of_length_le (by simp)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj := List.mem_range.1 hj
  simp only [ext, hj, ite_true]
  exact List.mem_range.2 (M.lt j hj)

theorem Matches.surj {i : ℕ} (hi : i < D.wires.length) : ∃ j < D.wires.length, π j = i := by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (M.ext_perm.mem_iff.2 (List.mem_range.2 hi))
  have hj := List.mem_range.1 hj
  simp only [ext, hj, ite_true] at e
  exact ⟨j, hj, e⟩

theorem Matches.ends_perm : (ends X).Perm ((ends D).map (renP ν)) := by
  unfold ends
  rw [M.bnd, List.map_append]
  refine List.Perm.append_left _ ?_
  have h1 : X.wires.flatMap (fun w => [w.1, w.2]) =
      (List.range D.wires.length).flatMap fun j =>
        [(X.wires.getD j default).1, (X.wires.getD j default).2] := by
    conv_lhs => rw [show X.wires = (List.range D.wires.length).map
      fun j => X.wires.getD j default from by
        apply List.ext_getElem (by simp [M.len])
        intro i h1 h2
        simp [h1]]
    rw [List.flatMap_map]
  have h2 : (D.wires.flatMap fun w => [w.1, w.2]).map (renP ν) =
      (List.range D.wires.length).flatMap fun i =>
        [renP ν (D.wires.getD i default).1, renP ν (D.wires.getD i default).2] := by
    conv_lhs => rw [show D.wires = (List.range D.wires.length).map
      fun j => D.wires.getD j default from by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [h1]]
    rw [List.flatMap_map, List.map_flatMap]
    simp
  rw [h1, h2]
  refine List.Perm.trans ?_ ((M.ext_perm.flatMap_right _))
  rw [List.flatMap_map]
  refine List.Perm.flatMap_left _ fun j hj => ?_
  have hj := List.mem_range.1 hj
  have hj' := M.lt j hj
  have hs : j < X.wires.length := M.len ▸ hj
  simp only [ext, hj, ite_true]
  rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hj', M.wire j hs hj']
  cases sw j
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

/-- Every leg of a matched diagram once. -/
theorem Matches.once :
    (X.outs ++ X.ins ++ X.wires.flatMap fun w => [w.1, w.2]).Perm (X.nodes.flatMap DNode.legs) := by
  have h1 : (ends D).Perm (D.nodes.flatMap DNode.legs) :=
    (List.perm_ext_iff_of_nodup M.wired.nodup (legs_nodup D M.wired.ids)).2 M.wired.legs
  have h2 : X.nodes.flatMap DNode.legs = (D.nodes.flatMap DNode.legs).map (renP ν) := by
    have := M.nodes
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.flatMap_cons, List.map_append, ih]
      congr 1
      simp only [DNode.legs, h.id, h.lens.1, h.lens.2, List.map_append, List.map_map]
      rfl
  rw [h2]
  exact M.ends_perm.trans (h1.map _)

theorem Matches.ids : (X.nodes.map (·.id)).Nodup := by
  have h : X.nodes.map (·.id) = (D.nodes.map (·.id)).map ν := by
    have := M.nodes
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, h.id]
  rw [h]
  refine M.wired.ids.map_on fun a ha b hb e => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
  exact M.inj m hm n hn e

theorem Matches.nodupS : (ends X).Nodup := by
  have h := M.ends_perm
  refine h.nodup_iff.2 (List.Nodup.map_on ?_ M.wired.nodup)
  exact fun p hp q hq e => M.renP_inj hp hq e

theorem Matches.value {p : Port} (hp : p ∈ ends D) (σ τ : ℕ → ℕ) :
    X.value σ (τ ∘ ext D.wires.length π) (renP ν p) = D.value σ τ p := by
  unfold Diagram.value
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    have hi' : i < X.bnd.length := by rw [M.bnd]; simpa using hi
    have e : X.bnd[i] = renP ν D.bnd[i] := by simp [M.bnd]
    rw [locate_bnd D M.wired.nodup i hi, ← e, locate_bnd X M.nodupS i hi']
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    obtain ⟨j, hj, rfl⟩ := M.surj hi
    have hs : j < X.wires.length := by simpa [M.len] using hj
    have hp' : D.wires[π j].1 = p ∨ D.wires[π j].2 = p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.imp Eq.symm Eq.symm
    rw [locate_wire D M.wired.nodup _ hi p hp',
      locate_wire X M.nodupS j hs (renP ν p) (by
        have e : X.wires[j] = _ := M.wire j hs hi
        rw [e]
        cases sw j
        · exact hp'.imp (congrArg (renP ν)) (congrArg (renP ν))
        · exact (hp'.imp (congrArg (renP ν)) (congrArg (renP ν))).symm)]
    simp [ext, hj]

theorem Matches.idsS : (X.nodes.map (·.id)).Nodup := by
  have : X.nodes.map (·.id) = (D.nodes.map (·.id)).map ν := by
    rw [List.map_map]
    have := M.nodes
    generalize X.nodes = a, D.nodes = b at this
    induction this with
    | nil => rfl
    | cons h _ ih => simp [h.id, ih]
  rw [this]
  refine List.Nodup.map_on ?_ M.wired.ids
  intro a ha b hb e
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
  exact M.inj n hn m hm e

theorem Matches.portDim {p : Port} (hp : p ∈ ends D) :
    E'.dimv (X.portDim (renP ν p)) = E.dimv (D.portDim p) := by
  obtain ⟨n, hn, e, hk⟩ := mem_legs.1 ((M.wired.legs p).1 hp)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
  have hl := M.nodes.length_eq
  have hi' : i < X.nodes.length := by simpa [hl] using hi
  have hm : NodeR ν E' E X.nodes[i] D.nodes[i] := by
    simpa using (List.forall₂_iff_get.1 M.nodes).2 i hi' hi
  obtain ⟨a, o, k⟩ := p
  simp only at e hk
  subst e
  rw [renP, ← hm.id, portDim_leg X M.idsS i hi' o k, portDim_leg D M.wired.ids i hi o k]
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hk ⊢
    exact getD_rel hm.ins hk
  · simp only [ite_true] at hk ⊢
    exact getD_rel hm.outs hk

theorem Matches.eval (hdim : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2) (σ : ℕ → ℕ) :
    X.eval E' σ = D.eval E σ := by
  unfold Diagram.eval
  have hlS : X.wires.length = D.wires.length := M.len
  rw [hlS]
  have key := sumOver_map2 (fun j => E'.dimv (X.wireDim j)) (fun j => E.dimv (D.wireDim j))
    (ext D.wires.length π) M.ext_inj (List.range D.wires.length) (fun j hj => by
      have hj := List.mem_range.1 hj
      have hi := M.lt j hj
      have hs : j < X.wires.length := hlS ▸ hj
      simp only [ext, hj, ite_true, Diagram.wireDim, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hs, Option.map_some, Option.getD_some]
      have hm := wire_ends_mem D (π j) hi
      have e : X.wires[j] = _ := M.wire j hs hi
      rw [e]
      show _ = id _
      cases sw j
      · exact (M.portDim hm.1).symm
      · rw [hdim _ (List.getElem_mem hi)]
        exact (M.portDim hm.2).symm)
    (fun τ => (X.nodes.map fun n => val E' id (n.node (X.value σ τ))).prod) (fun _ => 0)
  refine Eq.trans ?_ (key.symm.trans ?_)
  · rfl
  · rw [sumOver_perm _ M.ext_perm]
    congr 1
    funext τ
    congr 1
    have hall : ∀ n ∈ D.nodes, ∀ o k, k < (if o then n.outs.length else n.ins.length) →
        (⟨n.id, o, k⟩ : Port) ∈ ends D := fun n hn o k hk =>
      (M.wired.legs _).2 (mem_legs.2 ⟨n, hn, rfl, hk⟩)
    have hv : ∀ n ∈ D.nodes, ∀ m, NodeR ν E' E m n →
        val E' id (m.node (X.value (fun i => σ i) (τ ∘ ext D.wires.length π))) =
          val E id (n.node (D.value σ τ)) := fun n hn m hm =>
      val_match hm _ _ fun o k hk => by
        have := M.value (hall n hn o k hk) σ τ
        rwa [renP, ← hm.id] at this
    show X.nodes.map _ = _
    have hn := M.nodes
    generalize X.nodes = a at hn ⊢
    generalize D.nodes = b at hn hv ⊢
    induction hn with
    | nil => rfl
    | cons h _ ih =>
      rw [List.map_cons, List.map_cons, hv _ List.mem_cons_self _ h,
        ih fun n hn => hv n (List.mem_cons_of_mem _ hn)]

end

end ArchytasZX.Read
