/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdMeaning

/-!
# Composition and side by side

`seq s D₁ D₂` runs `D₁`, then `D₂`: output `k` of `D₁` is wired to input `k` of `D₂`, whose node
ids are raised by `s`. `par s D₁ D₂` puts `D₂` to the right of `D₁`. `mat_seq` is the matrix
product and `mat_par` the kronecker product.
-/

namespace ArchytasZX

open Finset

/-- The port with its node id raised by `s`. -/
def Port.shift (s : ℕ) (p : Port) : Port := ⟨p.node + s, p.out, p.pos⟩

/-- The node with its id raised by `s`. -/
def DNode.shift (s : ℕ) (n : DNode) : DNode := { n with id := n.id + s }

namespace Diagram

/-- First `D₁`, then `D₂`. -/
def seq (s : ℕ) (D₁ D₂ : Diagram) : Diagram :=
  { nodes := D₁.nodes ++ D₂.nodes.map (DNode.shift s)
    wires := D₁.outs.zip (D₂.ins.map (Port.shift s)) ++
      (D₁.wires ++ D₂.wires.map fun w => (w.1.shift s, w.2.shift s))
    outs := D₂.outs.map (Port.shift s)
    ins := D₁.ins }

/-- `D₁` to the left of `D₂`. -/
def par (s : ℕ) (D₁ D₂ : Diagram) : Diagram :=
  { nodes := D₁.nodes ++ D₂.nodes.map (DNode.shift s)
    wires := D₁.wires ++ D₂.wires.map fun w => (w.1.shift s, w.2.shift s)
    outs := D₁.outs ++ D₂.outs.map (Port.shift s)
    ins := D₁.ins ++ D₂.ins.map (Port.shift s) }

variable {D₁ D₂ S : Diagram} {s : ℕ} {E : Env}

theorem legs_node {D : Diagram} {p : Port} (hp : p ∈ D.legs) : ∃ n ∈ D.nodes, n.id = p.node := by
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 hp
  refine ⟨n, hn, ?_⟩
  unfold DNode.legs at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl

theorem legs_shift (hn : S.nodes = D₁.nodes ++ D₂.nodes.map (DNode.shift s)) :
    S.legs = D₁.legs ++ D₂.legs.map (Port.shift s) := by
  unfold legs
  rw [hn, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun n _ => ?_
  simp [DNode.legs, DNode.shift, Port.shift, Function.comp_def]

theorem good_of_perm (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (hn : S.nodes = D₁.nodes ++ D₂.nodes.map (DNode.shift s))
    (hp : (DBridge.ends S).Perm (DBridge.ends D₁ ++ (DBridge.ends D₂).map (Port.shift s))) :
    S.Good := by
  refine ⟨?_, ?_⟩
  · rw [hn, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨h₁.1, ?_, ?_⟩
    · have := h₂.1.map (fun a b (h : a + s = b + s) => Nat.add_right_cancel h)
      rwa [List.map_map] at this
    · rintro _ ha _ hb rfl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, e⟩ := List.mem_map.1 hb
      have := hs x hx
      simp only [Function.comp, DNode.shift] at e
      omega
  · rw [legs_shift hn]
    exact hp.trans (h₁.2.append (h₂.2.map _))

theorem portDim_left (hn : S.nodes = D₁.nodes ++ D₂.nodes.map (DNode.shift s)) {p : Port}
    (hp : p ∈ D₁.legs) : S.portDim p = D₁.portDim p := by
  obtain ⟨n, hm, he⟩ := legs_node hp
  unfold portDim
  rw [hn, List.find?_append]
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun n : DNode => decide (n.id = p.node)).2 ⟨n, hm, by simpa using he⟩)
  rw [hn']
  rfl

theorem portDim_right (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (hn : S.nodes = D₁.nodes ++ D₂.nodes.map (DNode.shift s)) (p : Port) :
    S.portDim (p.shift s) = D₂.portDim p := by
  unfold portDim
  have h1 : D₁.nodes.find? (fun n => decide (n.id = (p.shift s).node)) = none := by
    refine List.find?_eq_none.2 fun n hm => ?_
    have := hs n hm
    intro h
    have h' : n.id = p.node + s := of_decide_eq_true h
    omega
  have h2 : ((fun n : DNode => decide (n.id = (p.shift s).node)) ∘ DNode.shift s) =
      fun n => decide (n.id = p.node) := by
    funext n
    simp [DNode.shift, Port.shift]
  rw [hn, List.find?_append, h1, Option.none_or, List.find?_map, h2]
  cases D₂.nodes.find? fun n => decide (n.id = p.node) <;> rfl

theorem value_match {D : Diagram} (hD : D.Good) (g : Port → Port) (σ τ σ' τ' : ℕ → ℕ)
    (hb : ∀ i p, D.bnd[i]? = some p → S.value σ τ (g p) = σ' i)
    (hw : ∀ (j : ℕ) (w : Port × Port), D.wires[j]? = some w →
      S.value σ τ (g w.1) = τ' j ∧ S.value σ τ (g w.2) = τ' j) :
    ∀ p ∈ D.legs, S.value σ τ (g p) = D.value σ' τ' p := by
  intro p hp
  rcases List.mem_append.1 (hD.2.mem_iff.2 hp) with h | h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    rw [hb i p hi, value_bnd_at hD.nodup _ _ hi]
  · obtain ⟨w, hwm, hpw⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hwm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
    rcases hpw with rfl | rfl
    · rw [(hw j w hj).1, value_wire_at hD.nodup _ _ hj (.inl rfl)]
    · rw [(hw j w hj).2, value_wire_at hD.nodup _ _ hj (.inr rfl)]

theorem prodAt_mul (hn : S.nodes = D₁.nodes ++ D₂.nodes.map (DNode.shift s))
    (σ τ σ₁ τ₁ σ₂ τ₂ : ℕ → ℕ) (h₁ : ∀ p ∈ D₁.legs, S.value σ τ p = D₁.value σ₁ τ₁ p)
    (h₂ : ∀ p ∈ D₂.legs, S.value σ τ (p.shift s) = D₂.value σ₂ τ₂ p) :
    S.prodAt E σ τ = D₁.prodAt E σ₁ τ₁ * D₂.prodAt E σ₂ τ₂ := by
  unfold prodAt
  rw [hn, List.map_append, List.prod_append, List.map_map]
  have key : ∀ (n : DNode) (f g : Port → ℕ), (∀ p ∈ n.legs, f p = g p) → n.node f = n.node g := by
    intro n f g h
    unfold DNode.node
    congr 1
    · exact List.map_congr_left fun k hk => h _ (List.mem_append_left _ (List.mem_map_of_mem hk))
    · exact List.map_congr_left fun k hk => h _ (List.mem_append_right _ (List.mem_map_of_mem hk))
  congr 2
  · refine List.map_congr_left fun n hm => ?_
    rw [key n _ _ fun p hp => h₁ p (List.mem_flatMap.2 ⟨n, hm, hp⟩)]
  · refine List.map_congr_left fun n hm => ?_
    show val E id ((n.shift s).node (S.value σ τ)) = _
    rw [show (n.shift s).node (S.value σ τ) = n.node (fun p => S.value σ τ (p.shift s)) from rfl,
      key n _ _ fun p hp => h₂ p (List.mem_flatMap.2 ⟨n, hm, hp⟩)]

theorem sumOver_mul (d₁ d₂ : ℕ → ℕ) (l₁ l₂ : List ℕ) (f g : (ℕ → ℕ) → ℂ) (σ₁ σ₂ : ℕ → ℕ) :
    sumOver d₁ l₁ (fun x => sumOver d₂ l₂ (fun y => f x * g y) σ₂) σ₁ =
      sumOver d₁ l₁ f σ₁ * sumOver d₂ l₂ g σ₂ := by
  simp only [← mul_sumOver]
  rw [mul_comm, mul_sumOver]
  exact sumOver_congr _ _ _ _ _ fun _ _ _ => mul_comm _ _

theorem prodAt_below (D : Diagram) (E : Env) (σ : ℕ → ℕ) :
    Below D.wires.length (D.prodAt E σ) := fun _ _ h => prodAt_congr E σ σ _ _ (fun _ _ => rfl) h

theorem flat_zip : ∀ (l₁ l₂ : List Port), l₁.length = l₂.length →
    ((l₁.zip l₂).flatMap fun w => [w.1, w.2]).Perm (l₁ ++ l₂)
  | [], [], _ => .refl _
  | a :: l₁, b :: l₂, h => by
    have ih := flat_zip l₁ l₂ (by simpa using h)
    rw [List.perm_iff_count] at ih ⊢
    intro x
    have := ih x
    simp only [List.zip_cons_cons, List.flatMap_cons, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem flat_shift (ws : List (Port × Port)) :
    ((ws.map fun w => (w.1.shift s, w.2.shift s)).flatMap fun w => [w.1, w.2]) =
      (ws.flatMap fun w => [w.1, w.2]).map (Port.shift s) := by
  rw [List.flatMap_map, List.map_flatMap]
  rfl

/-! ## Composition -/

theorem seq_good (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (hl : D₁.outs.length = D₂.ins.length) : (seq s D₁ D₂).Good := by
  refine good_of_perm h₁ h₂ hs rfl ?_
  have hz := flat_zip D₁.outs (D₂.ins.map (Port.shift s)) (by simpa using hl)
  unfold DBridge.ends bnd seq
  simp only [List.flatMap_append, flat_shift, List.map_append]
  rw [List.perm_iff_count] at hz ⊢
  intro x
  have := hz x
  simp only [List.count_append] at this ⊢
  omega

variable {n m k : ℕ} {a : Fin n → ℕ} {b : Fin k → ℕ} {c : Fin m → ℕ}

theorem mem_legs_of_out {D : Diagram} (h : D.Good) {p : Port} (hp : p ∈ D.outs) : p ∈ D.legs :=
  h.2.mem_iff.1 (List.mem_append_left _ (List.mem_append_left _ hp))

theorem mem_legs_of_in {D : Diagram} (h : D.Good) {p : Port} (hp : p ∈ D.ins) : p ∈ D.legs :=
  h.2.mem_iff.1 (List.mem_append_left _ (List.mem_append_right _ hp))

theorem mem_legs_of_wire {D : Diagram} (h : D.Good) {w : Port × Port} (hw : w ∈ D.wires) :
    w.1 ∈ D.legs :=
  h.2.mem_iff.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩))

theorem seq_shape (h₁ : D₁.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (t₁ : D₁.HasShape E b c) (t₂ : D₂.HasShape E a b) : (seq s D₁ D₂).HasShape E a c := by
  constructor
  · rw [← t₂.1]
    simp only [seq, List.map_map]
    exact List.map_congr_left fun p _ => congrArg E.dimv (portDim_right (S := seq s D₁ D₂) hs rfl p)
  · rw [← t₁.2]
    exact List.map_congr_left fun p hp =>
      congrArg E.dimv
        (portDim_left (S := seq s D₁ D₂) (D₂ := D₂) (s := s) rfl (mem_legs_of_in h₁ hp))

theorem eval_seq (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (hl : D₁.outs.length = D₂.ins.length) (σ : ℕ → ℕ) :
    (seq s D₁ D₂).eval E σ =
      sumOver (fun j => E.dimv ((seq s D₁ D₂).wireDim j)) (List.range D₁.outs.length)
        (fun y => D₂.eval E (glue D₂.outs.length σ y) *
          D₁.eval E (glue D₁.outs.length y fun l => σ (D₂.outs.length + l))) (fun _ => 0) := by
  have hg := seq_good h₁ h₂ hs hl
  have hW : (seq s D₁ D₂).wires.length = D₁.outs.length + (D₁.wires.length + D₂.wires.length) := by
    simp [seq, hl]
  have hb := prodAt_below (seq s D₁ D₂) E σ
  rw [hW] at hb
  have hzl : (D₁.outs.zip (D₂.ins.map (Port.shift s))).length = D₁.outs.length := by simp [hl]
  show sumOver _ (List.range (seq s D₁ D₂).wires.length) ((seq s D₁ D₂).prodAt E σ) _ = _
  rw [hW, sumOver_range_add _ _ _ _ hb]
  refine sumOver_congr _ _ _ _ _ fun y _ _ => ?_
  rw [sumOver_range_add _ _ _ _ fun τ τ' h => hb _ _ fun l hlt => by
    unfold glue; split_ifs with hc
    · rfl
    · exact h _ (by omega)]
  have hw1 : ∀ j < D₁.wires.length, (seq s D₁ D₂).wires[D₁.outs.length + j]? = D₁.wires[j]? := by
    intro j hj
    simp only [seq]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1; omega
  have hw2 : ∀ j, (seq s D₁ D₂).wires[D₁.outs.length + (D₁.wires.length + j)]? =
      D₂.wires[j]?.map fun w => (w.1.shift s, w.2.shift s) := by
    intro j
    simp only [seq]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_map]
    congr 2; omega
  have key : ∀ x₁ x₂ : ℕ → ℕ,
      (seq s D₁ D₂).prodAt E σ (glue D₁.outs.length y (glue D₁.wires.length x₁ x₂)) =
      D₁.prodAt E (glue D₁.outs.length y fun l => σ (D₂.outs.length + l)) x₁ *
        D₂.prodAt E (glue D₂.outs.length σ y) x₂ := by
    intro x₁ x₂
    refine prodAt_mul rfl _ _ _ _ _ _ ?_ ?_
    · refine value_match h₁ id _ _ _ _ (fun i p hp => ?_) (fun j w hw => ?_)
      · by_cases hi : i < D₁.outs.length
        · have hp' : D₁.outs[i]? = some p := by
            rw [bnd, List.getElem?_append_left hi] at hp; exact hp
          have hj : (seq s D₁ D₂).wires[i]? = some (p, (D₂.ins[i]'(by omega)).shift s) := by
            simp only [seq]
            rw [List.getElem?_append_left (by omega), List.getElem?_zip_eq_some]
            exact ⟨hp', by simp [List.getElem?_eq_getElem (show i < D₂.ins.length by omega)]⟩
          refine (value_wire_at hg.nodup _ _ hj (.inl rfl)).trans ?_
          simp [glue, hi]
        · have hp' : D₁.ins[i - D₁.outs.length]? = some p := by
            rw [bnd, List.getElem?_append_right (by omega)] at hp; exact hp
          have e : glue D₁.outs.length y (fun l => σ (D₂.outs.length + l)) i =
              σ (D₂.outs.length + (i - D₁.outs.length)) := by simp [glue, hi]
          rw [e]
          refine value_bnd_at hg.nodup _ _ ?_
          simp only [bnd, seq]
          rw [List.getElem?_append_right (by simp)]
          simpa using hp'
      · have hj := (List.getElem?_eq_some_iff.1 hw).1
        have hw' := (hw1 j hj).trans hw
        have e : glue D₁.outs.length y (glue D₁.wires.length x₁ x₂) (D₁.outs.length + j) =
            x₁ j := by
          simp [glue, hj]
        exact ⟨(value_wire_at hg.nodup _ _ hw' (.inl rfl)).trans e,
          (value_wire_at hg.nodup _ _ hw' (.inr rfl)).trans e⟩
    · refine value_match h₂ (Port.shift s) _ _ _ _ (fun i p hp => ?_) (fun j w hw => ?_)
      · by_cases hi : i < D₂.outs.length
        · have hp' : D₂.outs[i]? = some p := by
            rw [bnd, List.getElem?_append_left hi] at hp; exact hp
          rw [show glue D₂.outs.length σ y i = σ i by simp [glue, hi]]
          refine value_bnd_at hg.nodup _ _ ?_
          simp only [bnd, seq]
          rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hp']
          rfl
        · have hp' : D₂.ins[i - D₂.outs.length]? = some p := by
            rw [bnd, List.getElem?_append_right (by omega)] at hp; exact hp
          have hi' := (List.getElem?_eq_some_iff.1 hp').1
          have hj : (seq s D₁ D₂).wires[i - D₂.outs.length]? =
              some (D₁.outs[i - D₂.outs.length]'(by omega), p.shift s) := by
            simp only [seq]
            rw [List.getElem?_append_left (by omega), List.getElem?_zip_eq_some]
            exact ⟨List.getElem?_eq_getElem _, by simp [hp']⟩
          rw [value_wire_at hg.nodup _ _ hj (.inr rfl)]
          simp [glue, hi, show i - D₂.outs.length < D₁.outs.length by omega]
      · have hw' := hw2 j
        rw [hw] at hw'
        have e : glue D₁.outs.length y (glue D₁.wires.length x₁ x₂)
            (D₁.outs.length + (D₁.wires.length + j)) = x₂ j := by simp [glue]
        exact ⟨(value_wire_at hg.nodup _ _ hw' (.inl rfl)).trans e,
          (value_wire_at hg.nodup _ _ hw' (.inr rfl)).trans e⟩
  simp only [key]
  rw [sumOver_mul, mul_comm]
  congr 1
  · refine sumOver_congr_dim _ _ _ (fun j hj => ?_) _ _
    unfold wireDim
    rw [hw2 j]
    cases h : D₂.wires[j]? with
    | none => simp_all
    | some w => exact congrArg E.dimv (portDim_right (S := seq s D₁ D₂) hs rfl w.1)
  · refine sumOver_congr_dim _ _ _ (fun j hj => ?_) _ _
    unfold wireDim
    rw [hw1 j (List.mem_range.1 hj)]
    cases h : D₁.wires[j]? with
    | none => simp_all
    | some w =>
      exact congrArg E.dimv (portDim_left (S := seq s D₁ D₂) (D₂ := D₂) (s := s) rfl
        (mem_legs_of_wire h₁ (List.mem_of_getElem? h)))

theorem mat_seq (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (t₁ : D₁.HasShape E b c) (t₂ : D₂.HasShape E a b) :
    mat E (seq s D₁ D₂) a c = mat E D₂ a b * mat E D₁ b c := by
  obtain ⟨o1, i1⟩ := t₁.lens
  obtain ⟨o2, i2⟩ := t₂.lens
  ext o i
  rw [Matrix.mul_apply]
  show (seq s D₁ D₂).eval E _ = _
  rw [eval_seq h₁ h₂ hs (by omega), o1, o2, sumOver_range_eq' _ b fun j => ?_]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show _ = D₂.eval E _ * D₁.eval E _
    congr 1
    · refine eval_congr E _ _ fun l hl => ?_
      unfold slots glue
      split_ifs with h
      · rfl
      · rfl
    · refine eval_congr E _ _ fun l hl => ?_
      unfold slots
      congr 1
      funext l
      simp [glue]
  · have hj : (seq s D₁ D₂).wires[j.val]? = some (D₁.outs[j.val]'(by omega),
        (D₂.ins[j.val]'(by omega)).shift s) := by
      simp only [seq]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem _,
        by simp [List.getElem?_eq_getElem (show j.val < D₂.ins.length by omega)]⟩
    unfold wireDim
    rw [hj]
    show E.dimv ((seq s D₁ D₂).portDim _) = _
    rw [portDim_left (S := seq s D₁ D₂) (D₂ := D₂) (s := s) rfl
      (mem_legs_of_out h₁ (List.getElem_mem _))]
    exact t₁.out j (List.getElem?_eq_getElem _)

/-! ## Side by side -/

/-- The leg values of two groups of legs, the first group first. -/
def joinLegs {n₁ n₂ : ℕ} (a₁ : Fin n₁ → ℕ) (a₂ : Fin n₂ → ℕ) :
    ((l : Fin n₁) → Fin (a₁ l)) × ((l : Fin n₂) → Fin (a₂ l)) ≃
      ((l : Fin (n₁ + n₂)) → Fin (Fin.append a₁ a₂ l)) where
  toFun x l := ⟨Fin.append (fun l => (x.1 l : ℕ)) (fun l => (x.2 l : ℕ)) l, by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left]; exact (x.1 l).2
    · simp only [Fin.append_right]; exact (x.2 l).2⟩
  invFun x := (fun l => ⟨x (Fin.castAdd n₂ l), by simpa using (x (Fin.castAdd n₂ l)).2⟩,
    fun l => ⟨x (Fin.natAdd n₁ l), by simpa using (x (Fin.natAdd n₁ l)).2⟩)
  left_inv x := by
    ext l <;> simp
  right_inv x := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> ext <;> simp

theorem par_good (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s) :
    (par s D₁ D₂).Good := by
  refine good_of_perm h₁ h₂ hs rfl ?_
  unfold DBridge.ends bnd par
  simp only [List.flatMap_append, flat_shift, List.map_append]
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append]
  omega

theorem par_shape {n₁ n₂ m₁ m₂ : ℕ} {a₁ : Fin n₁ → ℕ} {a₂ : Fin n₂ → ℕ} {b₁ : Fin m₁ → ℕ}
    {b₂ : Fin m₂ → ℕ} (h₁ : D₁.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (t₁ : D₁.HasShape E a₁ b₁) (t₂ : D₂.HasShape E a₂ b₂) :
    (par s D₁ D₂).HasShape E (Fin.append a₁ a₂) (Fin.append b₁ b₂) := by
  have hr : ∀ p, E.dimv ((par s D₁ D₂).portDim (p.shift s)) = E.dimv (D₂.portDim p) :=
    fun p => congrArg E.dimv (portDim_right (S := par s D₁ D₂) hs rfl p)
  have hl : ∀ p ∈ D₁.legs, E.dimv ((par s D₁ D₂).portDim p) = E.dimv (D₁.portDim p) :=
    fun p hp => congrArg E.dimv (portDim_left (S := par s D₁ D₂) (D₂ := D₂) (s := s) rfl hp)
  constructor
  · rw [List.ofFn_fin_append, ← t₁.1, ← t₂.1]
    show ((D₁.outs ++ D₂.outs.map (Port.shift s)).map _) = _
    rw [List.map_append, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun p hp => hl p (mem_legs_of_out h₁ hp))
      (List.map_congr_left fun p _ => hr p)
  · rw [List.ofFn_fin_append, ← t₁.2, ← t₂.2]
    show ((D₁.ins ++ D₂.ins.map (Port.shift s)).map _) = _
    rw [List.map_append, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun p hp => hl p (mem_legs_of_in h₁ hp))
      (List.map_congr_left fun p _ => hr p)

theorem eval_par (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (σ σ₁ σ₂ : ℕ → ℕ)
    (ho₁ : ∀ l < D₁.outs.length, σ₁ l = σ l)
    (ho₂ : ∀ l < D₂.outs.length, σ₂ l = σ (D₁.outs.length + l))
    (hi₁ : ∀ l < D₁.ins.length, σ₁ (D₁.outs.length + l) =
      σ (D₁.outs.length + D₂.outs.length + l))
    (hi₂ : ∀ l < D₂.ins.length, σ₂ (D₂.outs.length + l) =
      σ (D₁.outs.length + D₂.outs.length + (D₁.ins.length + l))) :
    (par s D₁ D₂).eval E σ = D₁.eval E σ₁ * D₂.eval E σ₂ := by
  have hg := par_good h₁ h₂ hs
  have hW : (par s D₁ D₂).wires.length = D₁.wires.length + D₂.wires.length := by simp [par]
  have hb := prodAt_below (par s D₁ D₂) E σ
  rw [hW] at hb
  show sumOver _ (List.range (par s D₁ D₂).wires.length) ((par s D₁ D₂).prodAt E σ) _ = _
  rw [hW, sumOver_range_add _ _ _ _ hb]
  have hw1 : ∀ j < D₁.wires.length, (par s D₁ D₂).wires[j]? = D₁.wires[j]? := fun j hj => by
    simp only [par]; rw [List.getElem?_append_left hj]
  have hw2 : ∀ j, (par s D₁ D₂).wires[D₁.wires.length + j]? =
      D₂.wires[j]?.map fun w => (w.1.shift s, w.2.shift s) := fun j => by
    simp only [par]
    rw [List.getElem?_append_right (by omega), List.getElem?_map]
    congr 2; omega
  have hbnd : (par s D₁ D₂).bnd =
      D₁.outs ++ D₂.outs.map (Port.shift s) ++ (D₁.ins ++ D₂.ins.map (Port.shift s)) := rfl
  have key : ∀ x₁ x₂ : ℕ → ℕ, (par s D₁ D₂).prodAt E σ (glue D₁.wires.length x₁ x₂) =
      D₁.prodAt E σ₁ x₁ * D₂.prodAt E σ₂ x₂ := by
    intro x₁ x₂
    refine prodAt_mul rfl _ _ _ _ _ _ ?_ ?_
    · refine value_match h₁ id _ _ _ _ (fun i p hp => ?_) (fun j w hw => ?_)
      · by_cases hi : i < D₁.outs.length
        · rw [ho₁ i hi]
          refine value_bnd_at hg.nodup _ _ ?_
          rw [bnd, List.getElem?_append_left hi] at hp
          rw [hbnd, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi, hp]
          rfl
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
          rw [bnd, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hp
          have hl := (List.getElem?_eq_some_iff.1 hp).1
          rw [hi₁ l hl]
          refine value_bnd_at hg.nodup _ _ ?_
          rw [hbnd, List.getElem?_append_right (by simp),
            show D₁.outs.length + D₂.outs.length + l -
              (D₁.outs ++ D₂.outs.map (Port.shift s)).length = l by simp,
            List.getElem?_append_left hl, hp]
          rfl
      · have hj := (List.getElem?_eq_some_iff.1 hw).1
        have hw' := (hw1 j hj).trans hw
        have e : glue D₁.wires.length x₁ x₂ j = x₁ j := by simp [glue, hj]
        exact ⟨(value_wire_at hg.nodup _ _ hw' (.inl rfl)).trans e,
          (value_wire_at hg.nodup _ _ hw' (.inr rfl)).trans e⟩
    · refine value_match h₂ (Port.shift s) _ _ _ _ (fun i p hp => ?_) (fun j w hw => ?_)
      · by_cases hi : i < D₂.outs.length
        · rw [ho₂ i hi]
          refine value_bnd_at hg.nodup _ _ ?_
          rw [bnd, List.getElem?_append_left hi] at hp
          rw [hbnd, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, hp]
          rfl
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
          rw [bnd, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hp
          have hl := (List.getElem?_eq_some_iff.1 hp).1
          rw [hi₂ l hl]
          refine value_bnd_at hg.nodup _ _ ?_
          rw [hbnd, List.getElem?_append_right (by simp),
            show D₁.outs.length + D₂.outs.length + (D₁.ins.length + l) -
              (D₁.outs ++ D₂.outs.map (Port.shift s)).length = D₁.ins.length + l by simp,
            List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, hp]
          rfl
      · have hw' := hw2 j
        rw [hw] at hw'
        have e : glue D₁.wires.length x₁ x₂ (D₁.wires.length + j) = x₂ j := by simp [glue]
        exact ⟨(value_wire_at hg.nodup _ _ hw' (.inl rfl)).trans e,
          (value_wire_at hg.nodup _ _ hw' (.inr rfl)).trans e⟩
  simp only [key]
  rw [sumOver_mul]
  congr 1
  · refine sumOver_congr_dim _ _ _ (fun j hj => ?_) _ _
    unfold wireDim
    rw [hw1 j (List.mem_range.1 hj)]
    cases h : D₁.wires[j]? with
    | none => simp_all
    | some w =>
      exact congrArg E.dimv (portDim_left (S := par s D₁ D₂) (D₂ := D₂) (s := s) rfl
        (mem_legs_of_wire h₁ (List.mem_of_getElem? h)))
  · refine sumOver_congr_dim _ _ _ (fun j hj => ?_) _ _
    unfold wireDim
    rw [hw2 j]
    cases h : D₂.wires[j]? with
    | none => simp_all
    | some w => exact congrArg E.dimv (portDim_right (S := par s D₁ D₂) hs rfl w.1)

theorem ext0_append {n₁ n₂ : ℕ} (x : Fin n₁ → ℕ) (y : Fin n₂ → ℕ) :
    ext0 (Fin.append x y) = glue n₁ (ext0 x) (ext0 y) := by
  funext l
  simp only [ext0, glue]
  by_cases h : l < n₁
  · rw [dite_eq_left (by omega), ite_eq_left h, dite_eq_left h]
    exact Fin.append_left x y ⟨l, h⟩
  · rw [ite_eq_right h]
    by_cases h' : l - n₁ < n₂
    · rw [dite_eq_left (by omega), dite_eq_left h']
      have := Fin.append_right x y ⟨l - n₁, h'⟩
      rw [← this]
      congr 1
      ext
      simp
      omega
    · rw [dite_eq_right (by omega), dite_eq_right h']

theorem mat_par {n₁ n₂ m₁ m₂ : ℕ} {a₁ : Fin n₁ → ℕ} {a₂ : Fin n₂ → ℕ} {b₁ : Fin m₁ → ℕ}
    {b₂ : Fin m₂ → ℕ} (h₁ : D₁.Good) (h₂ : D₂.Good) (hs : ∀ n ∈ D₁.nodes, n.id < s)
    (t₁ : D₁.HasShape E a₁ b₁) (t₂ : D₂.HasShape E a₂ b₂) :
    mat E (par s D₁ D₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      Matrix.reindex (joinLegs a₁ a₂) (joinLegs b₁ b₂)
        (Matrix.kroneckerMap (· * ·) (mat E D₁ a₁ b₁) (mat E D₂ a₂ b₂)) := by
  obtain ⟨o1, i1⟩ := t₁.lens
  obtain ⟨o2, i2⟩ := t₂.lens
  ext o i
  obtain ⟨⟨oa, ob⟩, rfl⟩ := (joinLegs a₁ a₂).surjective o
  obtain ⟨⟨ia, ib⟩, rfl⟩ := (joinLegs b₁ b₂).surjective i
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  have hs' : slots (fun l => ((joinLegs a₁ a₂ (oa, ob)) l : ℕ))
      (fun l => ((joinLegs b₁ b₂ (ia, ib)) l : ℕ)) =
      glue (n₁ + n₂) (glue n₁ (ext0 fun l => (oa l : ℕ)) (ext0 fun l => (ob l : ℕ)))
        (glue m₁ (ext0 fun l => (ia l : ℕ)) (ext0 fun l => (ib l : ℕ))) := by
    rw [← ext0_append, ← ext0_append]; rfl
  show (par s D₁ D₂).eval E _ = D₁.eval E _ * D₂.eval E _
  rw [hs']
  refine eval_par h₁ h₂ hs _ _ _ (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_) fun l hl => ?_
  · simp [slots, glue, show l < n₁ by omega, show l < n₁ + n₂ by omega]
  · simp [slots, glue, o1, show l < n₂ by omega]
  · simp [slots, glue, o1, o2, show l < m₁ by omega]
  · simp [slots, glue, o1, o2, i1]

end Diagram

end ArchytasZX
