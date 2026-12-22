/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.DiagramBridge

/-!
# The diagram bridge in parts

`bridgeR_ok` proves `bridgeD` from its conjuncts as separate hypotheses, without the check that no
port key occurs twice: the node legs are distinct ports, each found among the ends, and as many as
the ends (`ends_nodup`). `all_run` and `RunOK.cat` split the node check into runs, `PackOK.cat` the
packing of the wires.
-/

namespace ArchytasZX
namespace DBridge

/-- A leg found at its label is a boundary port or wire end. -/
theorem mem_of_leg (P K off WB : ℕ) (D : Diagram)
    (hpos : ∀ p ∈ ends D, p.pos < P ∧ pkey P p < 2 ^ K) (hW : packW P K D.wires = WB)
    (p : Port) (hp : p.pos < P) (l : ℕ) (h : legOK P K off WB D p l = true) : p ∈ ends D := by
  unfold legOK at h
  split_ifs at h with hl
  · simp only [beq_iff_eq] at h
    obtain ⟨hi, hbi⟩ := List.getElem?_eq_some_iff.1 h
    exact List.mem_append_left _ (hbi ▸ List.getElem_mem hi)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hj, hh⟩ := h
    have hk : ∀ w ∈ D.wires, pkey P w.1 < 2 ^ K ∧ pkey P w.2 < 2 ^ K := fun w hw' =>
      ⟨(hpos w.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw', by simp⟩))).2,
        (hpos w.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw', by simp⟩))).2⟩
    have hmem := wire_ends_mem D (l - off) hj
    rcases wireHas_ok P K WB D.wires hW (l - off) hj hk _ hh with e | e
    · exact pkey_inj P _ _ (hpos _ hmem.1).1 hp e ▸ hmem.1
    · exact pkey_inj P _ _ (hpos _ hmem.2).1 hp e ▸ hmem.2

/-- Every node leg is an end when the nodes pass `nodeOKD`. -/
theorem legs_sub (P K b off WB T : ℕ) (D : Diagram) (N : Net)
    (hP : ∀ n ∈ D.nodes, n.outs.length ≤ P ∧ n.ins.length ≤ P)
    (hpos : ∀ p ∈ ends D, p.pos < P ∧ pkey P p < 2 ^ K) (hW : packW P K D.wires = WB)
    (hlen : N.nodes.length = D.nodes.length)
    (hn : (D.nodes.zip N.nodes).all (fun q => nodeOKD P K b off WB T D q.1 q.2) = true) :
    D.nodes.flatMap DNode.legs ⊆ ends D := by
  intro p hp
  obtain ⟨n, hnm, hpn⟩ := List.mem_flatMap.1 hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hnm
  have h := all_zip_get _ _ _ hn i hi (by omega)
  unfold nodeOKD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, ho⟩, hi'⟩, hao⟩, hai⟩ := h
  obtain ⟨hPo, hPi⟩ := hP _ (List.getElem_mem hi)
  unfold DNode.legs at hpn
  simp only [List.mem_append, List.mem_map, List.mem_range] at hpn
  rcases hpn with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have := all_zip_get _ _ _ hao k (by simpa using hk) (by omega)
    simp only [List.getElem_range, Bool.and_eq_true] at this
    exact mem_of_leg P K off WB D hpos hW _ (by simp; omega) _ this.1
  · have := all_zip_get _ _ _ hai k (by simpa using hk) (by omega)
    simp only [List.getElem_range, Bool.and_eq_true] at this
    exact mem_of_leg P K off WB D hpos hW _ (by simp; omega) _ this.1

/-- Distinct legs, all of them ends and as many as the ends: no end occurs twice. -/
theorem ends_nodup (D : Diagram) (hid : (D.nodes.map (·.id)).Nodup)
    (hsub : D.nodes.flatMap DNode.legs ⊆ ends D)
    (hcnt : (D.nodes.map fun n => n.outs.length + n.ins.length).sum = (ends D).length) :
    (ends D).Nodup :=
  (((legs_nodup D hid).subperm hsub).perm_of_length_le (by
    rw [← hcnt, List.length_flatMap]; simp [DNode.legs])).nodup_iff.1 (legs_nodup D hid)

theorem nodupB_of : ∀ (ls : List ℕ) (m : ℕ), ls.Nodup → (∀ l ∈ ls, m.testBit l = false) →
    nodupB ls m = true
  | [], _, _, _ => rfl
  | l :: ls, m, hn, h => by
    obtain ⟨hl, hn'⟩ := List.nodup_cons.1 hn
    have ih := nodupB_of ls (m ||| 2 ^ l) hn' fun x hx => by
      have hne : l ≠ x := fun e => hl (e ▸ hx)
      rw [Nat.testBit_lor, h x (List.mem_cons_of_mem _ hx), Nat.testBit_two_pow]
      simp [hne]
    simp only [nodupB, h l List.mem_cons_self, Bool.not_false, Bool.true_and]
    revert ih; generalize m ||| 2 ^ l = m'; cases m' <;> exact id

/-- The conjuncts of `bridgeD` on lengths, node ids and boundary. -/
def bridgeH (P off : ℕ) (D : Diagram) (N : Net) : Bool :=
  decide (D.bnd.length ≤ off) && incrL (D.nodes.map (·.id)) &&
    D.nodes.all (fun n => decide (n.outs.length ≤ P) && decide (n.ins.length ≤ P)) &&
    N.bnd == List.range D.bnd.length && N.nodes.length == D.nodes.length

/-- `bridgeD` from its parts, the node ids increasing, no check of the port keys. -/
theorem bridgeR_ok (P K b off WB T : ℕ) (D : Diagram) (N : Net) (L : List (ℕ × ℕ))
    (h0 : bridgeH P off D N = true)
    (hk : (ends D).all (fun p => decide (p.pos < P) && decide (pkey P p < 2 ^ K)) = true)
    (hW : (packW P K D.wires == WB) = true)
    (hc : ((D.nodes.map fun n => n.outs.length + n.ins.length).sum == (ends D).length) = true)
    (hl : labsOK b T D.bnd.length off D.wires.length L = true)
    (hi : (N.int == (List.range D.wires.length).map (off + ·)) = true)
    (hn : (D.nodes.zip N.nodes).all (fun q => nodeOKD P K b off WB T D q.1 q.2) = true) :
    bridgeD P K b off WB T D N L = true := by
  unfold bridgeH at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨hoff, hinc⟩, hP⟩, hbnd⟩, hlen⟩ := h0
  have hid := incrL_ok _ hinc
  have hpos : ∀ p ∈ ends D, p.pos < P ∧ pkey P p < 2 ^ K := by
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hk
  have hP' : ∀ n ∈ D.nodes, n.outs.length ≤ P ∧ n.ins.length ≤ P := by
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hP
  have hsub := legs_sub P K b off WB T D N hP' hpos (beq_iff_eq.1 hW) (beq_iff_eq.1 hlen) hn
  have hnd := ends_nodup D hid hsub (beq_iff_eq.1 hc)
  have hnk : ((ends D).map (pkey P)).Nodup := by
    refine List.Nodup.map_on (fun p hp q hq e => ?_) hnd
    exact pkey_inj P p q (hpos p hp).1 (hpos q hq).1 e
  unfold bridgeD
  simp only [hoff, nodupB_of _ 0 hid (by simp), hP, hk, nodupB_of _ 0 hnk (by simp), hW, hc, hl,
    hi, hbnd, hlen, hn, Bool.and_self]

/-- `xs` from position `a` passes `f` when its next `c` entries and the rest from `e` do. -/
theorem all_run {α : Type} (f : α → Bool) (xs : List α) (a c e : ℕ) (he : a + c = e)
    (h : ((xs.drop a).take c).all f = true) (t : (xs.drop e).all f = true) :
    (xs.drop a).all f = true := by
  subst he
  rw [← List.take_append_drop c (xs.drop a), List.all_append, h, List.drop_drop, t]
  rfl

/-- Two lists of one length whose pairs pass `f`. -/
def RunOK {α β : Type} (f : α × β → Bool) (xs : List α) (ys : List β) : Prop :=
  (xs.length == ys.length) = true ∧ (xs.zip ys).all f = true

theorem RunOK.cat {α β : Type} {f : α × β → Bool} {xs xs' : List α} {ys ys' : List β}
    (h : RunOK f xs ys) (h' : RunOK f xs' ys') : RunOK f (xs ++ xs') (ys ++ ys') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  rw [beq_iff_eq] at h1 h3
  refine ⟨by simp [h1, h3], ?_⟩
  rw [List.zip_append h1, List.all_append, h2, h4]
  rfl

/-- `n` wires packed as `s`. -/
def PackOK (P K n s : ℕ) (ws : List (Port × Port)) : Prop :=
  (ws.length == n) = true ∧ (packW P K ws == s) = true

theorem PackOK.cat {P K n m s t : ℕ} {ws ws' : List (Port × Port)} (h : PackOK P K n s ws)
    (h' : PackOK P K m t ws') :
    PackOK P K (n + m) (s + 2 ^ (2 * K * n) * t) (ws ++ ws') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  rw [beq_iff_eq] at h1 h2 h3 h4
  refine ⟨by simp [h1, h3], ?_⟩
  rw [beq_iff_eq]
  subst h1 h2 h4
  clear h3
  induction ws with
  | nil => simp [packW]
  | cons w ws ih =>
    simp only [List.cons_append, packW, ih, List.length_cons]
    rw [show 2 * K * (ws.length + 1) = 2 * K + 2 * K * ws.length by ring, pow_add]
    ring

theorem PackOK.eq {P K n s t : ℕ} {ws : List (Port × Port)} (h : PackOK P K n s ws)
    (e : (s == t) = true) : (packW P K ws == t) = true := by
  rw [beq_iff_eq] at e
  exact e ▸ h.2

theorem all_drop {α : Type} (f : α → Bool) (xs : List α)
    (h : (xs.drop 0).all f = true) : xs.all f = true := h

end DBridge
end ArchytasZX
