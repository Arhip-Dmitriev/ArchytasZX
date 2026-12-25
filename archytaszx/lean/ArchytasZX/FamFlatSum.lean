/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlatEval

/-!
# The entry of a flat diagram's expansion as a sum over its free values

`u p j i` is the value of leg `i` that copy `j` of the template leg `p` grows to. `Cons`: `u` reads
the boundary, agrees along the wires, links and pairs of `F` at `n` copies, in range. `Weight`: the
product of the template nodes' entries over their copies and of the pair nodes' entries.
`fam_eval`: when the assignments with nonzero weight are `v a`, `a ∈ S`, the entry of `F.famExpand n`
is the sum of their weights.
-/

namespace ArchytasZX

namespace FamDiagram

open List Diagram

variable (F : FamDiagram) (n : ℕ)

/-- The dimension index of the legs copy `j` of the template leg `p` grows to. -/
def dimC (p : Port) (j : ℕ) : ℕ := ixAt n F.legs p j (F.base.portDim p)

/-- A leg's value: a pair node's legs read the legs they are wired to. -/
def lv (u : Port → ℕ → ℕ → ℕ) : Leg → ℕ
  | .c p j i => u p j i
  | .f a j k out => match F.pairs[a]? with
    | some p => if out then u p.right k j else u p.left j (k - j - 1)
    | none => 0

/-- The values of a template side's legs in copy `j`. -/
def sideV (u : Port → ℕ → ℕ → ℕ) (x : ℕ) (out : Bool) (len j : ℕ) : List ℕ :=
  (range len).flatMap fun k => (range (F.cnt n j ⟨x, out, k⟩)).map (u ⟨x, out, k⟩ j)

/-- The entry of copy `j` of the template node `x`. -/
noncomputable def nodeW (E : Env) (u : Port → ℕ → ℕ → ℕ) (x : DNode) (j : ℕ) : ℂ :=
  val E id ⟨x.kind, F.sideV n u x.id true x.outs.length j, F.sideV n u x.id false x.ins.length j,
    ixAt n F.dim x.id j x.dim, ixAt n F.ph x.id j x.ph⟩

/-- The entry of the pair `(j, k)` of the pair box `p`. -/
noncomputable def pairW (E : Env) (u : Port → ℕ → ℕ → ℕ) (p : DPair) (q : ℕ × ℕ) : ℂ :=
  val E id ⟨p.node.kind, [u p.right q.2 q.1], [u p.left q.1 (q.2 - q.1 - 1)],
    ixAt n F.dim p.node.id (q.2 - q.1) p.node.dim, ixAt n F.ph p.node.id (q.2 - q.1) p.node.ph⟩

/-- The product of every node's entry in the expansion. -/
noncomputable def Weight (E : Env) (u : Port → ℕ → ℕ → ℕ) : ℂ :=
  (F.base.nodes.map fun x => ((range (F.cn n x.id)).map (F.nodeW n E u x)).prod).prod *
    (F.pairs.map fun p => ((jk n).map (F.pairW n E u p)).prod).prod

/-- An assignment reading `σ` on the boundary and agreeing along wires, links and pairs. -/
structure Cons (E : Env) (σ : ℕ → ℕ) (u : Port → ℕ → ℕ → ℕ) : Prop where
  bnd : ∀ i (hi : i < F.base.bnd.length), ∀ t < n, u F.base.bnd[i] t 0 = σ (i * n + t)
  wire : ∀ w ∈ F.base.wires, ∀ j < F.cn n w.1.node,
    u w.1 j 0 = u w.2 j 0 ∧ u w.1 j 0 < E.dimv (F.dimC n w.1 j)
  link0 : n = 0 → ∀ l ∈ F.links, u l.e2 0 0 = u l.e1 0 0 ∧ u l.e2 0 0 < E.dimv (F.dimC n l.e2 0)
  link : 0 < n → ∀ l ∈ F.links,
    (u l.e2 0 0 = u l.l2 0 0 ∧ u l.e2 0 0 < E.dimv (F.dimC n l.e2 0)) ∧
    (∀ j, j + 1 < n → u l.l1 j 0 = u l.l2 (j + 1) 0 ∧ u l.l1 j 0 < E.dimv (F.dimC n l.l1 j)) ∧
    (u l.l1 (n - 1) 0 = u l.e1 0 0 ∧ u l.l1 (n - 1) 0 < E.dimv (F.dimC n l.l1 (n - 1)))
  pair : ∀ p ∈ F.pairs, ∀ j k, j < k → k < n →
    u p.left j (k - j - 1) < E.dimv (F.dimC n p.left j) ∧
      u p.right k j < E.dimv (p.node.outs.getD 0 0)

/-- A leg's dimension index. -/
def flegDim : Leg → ℕ
  | .c p j _ => F.dimC n p j
  | .f a _ _ out => match F.pairs[a]? with
    | some p => if out then p.node.outs.getD 0 0 else p.node.ins.getD 0 0
    | none => 0

variable {F n}

theorem mem_zipIdx' {q : DPair × ℕ} (hq : q ∈ F.pairs.zipIdx) :
    F.pairs[q.2]? = some q.1 ∧ q.1 ∈ F.pairs := by
  have := List.mem_zipIdx hq
  obtain ⟨-, h2, h3⟩ := this
  refine ⟨?_, by rw [h3]; exact List.getElem_mem _⟩
  rw [List.getElem?_eq_getElem (by omega)]
  exact congrArg some (by simpa using h3.symm)

theorem flatMap_get' {α β : Type} (l : List α) (g : α → ℕ → β) (n : ℕ) :
    ∀ i (hi : i < l.length) t, t < n →
      (l.flatMap fun p => (range n).map (g p))[i * n + t]? = some (g l[i] t) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi t ht
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [List.getElem?_append_left (by simpa using ht)]; simp [ht]
    | succ i =>
      rw [List.getElem?_append_right (by simp; nlinarith)]
      have := ih i (by simpa using hi) t ht
      simp only [List.length_map, List.length_range, List.getElem_cons_succ]
      rw [← this]
      congr 1
      rw [Nat.succ_mul]; omega

theorem bndL_len : (F.bndL n).length = F.base.bnd.length * n := by
  simp [bndL, List.length_flatMap]

/-- `Cons` as agreement along the listed wires. -/
theorem cons_iff (E : Env) (σ : ℕ → ℕ) (u : Port → ℕ → ℕ → ℕ) :
    F.Cons n E σ u ↔ (∀ m (hm : m < (F.bndL n).length), F.lv u (F.bndL n)[m] = σ m) ∧
      ∀ w ∈ F.wiresL n, F.lv u w.1 = F.lv u w.2 ∧ F.lv u w.1 < E.dimv (F.flegDim n w.1) := by
  have hget : ∀ i (hi : i < F.base.bnd.length) t (ht : t < n) (hm : i * n + t < (F.bndL n).length),
      (F.bndL n)[i * n + t] = .c F.base.bnd[i] t 0 := fun i hi t ht hm => by
    have := flatMap_get' F.base.bnd (fun p t => Leg.c p t 0) n i hi t ht
    have this : (F.bndL n)[i * n + t]? = some (.c F.base.bnd[i] t 0) := this
    rw [List.getElem?_eq_getElem hm] at this
    exact Option.some.inj this
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun w hw => ?_⟩
    · have hm' := hm
      rw [bndL_len] at hm'
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at hm'
        · exact h0
      have hi : m / n < F.base.bnd.length := (Nat.div_lt_iff_lt_mul hn).2 hm'
      have ht : m % n < n := Nat.mod_lt _ hn
      have e : m = m / n * n + m % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
      have hg := hget (m / n) hi (m % n) ht (by omega)
      have hb := h.bnd (m / n) hi (m % n) ht
      simp only [← e] at hg hb
      rw [hg]; exact hb
    · unfold wiresL at hw
      rcases List.mem_append.1 hw with hw | hw
      · rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨w', hw', hw⟩ := List.mem_flatMap.1 hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
          exact h.wire w' hw' j (List.mem_range.1 hj)
        · obtain ⟨l, hl, hw⟩ := List.mem_flatMap.1 hw
          unfold linkL at hw
          split_ifs at hw with hn
          · rw [List.mem_singleton.1 hw]; exact h.link0 hn l hl
          · obtain ⟨h1, h2, h3⟩ := h.link (by omega) l hl
            simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
              List.not_mem_nil, or_false] at hw
            rcases hw with (rfl | ⟨j, hj, rfl⟩) | rfl
            · exact h1
            · exact h2 j (by omega)
            · exact h3
      · obtain ⟨q, hq, hw⟩ := List.mem_flatMap.1 hw
        obtain ⟨hq1, hq2⟩ := mem_zipIdx' hq
        obtain ⟨⟨j, k⟩, hr, hw⟩ := List.mem_flatMap.1 hw
        obtain ⟨h1, h2⟩ := (fmem_jk n).1 hr
        obtain ⟨p1, p2⟩ := h.pair _ hq2 j k h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp only [lv, hq1, flegDim]; exact ⟨by simp, p1⟩
        · simp only [lv, hq1, flegDim]; exact ⟨by simp, by simpa using p2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi t ht => ?_, fun w hw j hj => ?_, fun hn l hl => ?_, fun hn l hl => ?_,
      fun p hp j k hjk hk => ?_⟩
    · have hm : i * n + t < (F.bndL n).length := by
        rw [bndL_len]
        calc i * n + t < i * n + n := by omega
          _ = (i + 1) * n := by ring
          _ ≤ _ := Nat.mul_le_mul_right n hi
      have := h1 _ hm
      rwa [hget i hi t ht hm] at this
    · exact h2 (.c w.1 j 0, .c w.2 j 0) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)))
    · refine h2 (.c l.e2 0 0, .c l.e1 0 0) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨l, hl, ?_⟩)))
      simp [linkL, hn]
    · have hm : ∀ w ∈ linkL n l, w ∈ F.wiresL n := fun w hw =>
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hw⟩))
      have hn' : ¬ n = 0 := by omega
      refine ⟨h2 (.c l.e2 0 0, .c l.l2 0 0) (hm _ (by simp [linkL, hn'])),
        fun j hj => h2 (.c l.l1 j 0, .c l.l2 (j + 1) 0) (hm _ ?_),
        h2 (.c l.l1 (n - 1) 0, .c l.e1 0 0) (hm _ (by simp [linkL, hn']))⟩
      simp only [linkL, hn', ite_false, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hp
      have hq : (F.pairs[a], a) ∈ F.pairs.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨a, by simpa using ha, by simp⟩
      have hg : F.pairs[a]? = some F.pairs[a] := List.getElem?_eq_getElem ha
      have hm : ∀ w ∈ [((.c F.pairs[a].left j (k - j - 1), .f a j k false) : Leg × Leg),
          (.f a j k true, .c F.pairs[a].right k j)], w ∈ F.wiresL n := fun w hw =>
        List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq,
          List.mem_flatMap.2 ⟨(j, k), (fmem_jk n).2 ⟨hjk, hk⟩, hw⟩⟩)
      have e1 := h2 _ (hm _ List.mem_cons_self)
      have e2 := h2 _ (hm _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [lv, hg, flegDim, ite_true] at e1 e2
      exact ⟨e1.2, e2.2⟩

/-! ## Ports -/

theorem growC_getD (c : Port → ℕ) (x : ℕ) (out : Bool) (ds : List ℕ) {k i : ℕ} (hk : k < ds.length)
    (hi : i < c ⟨x, out, k⟩) :
    (growC c x out ds).getD (posC c ⟨x, out, k⟩ + i) 0 = ds.getD k 0 := by
  obtain ⟨m, hm⟩ : ∃ m, ds.length = k + (1 + m) := ⟨ds.length - k - 1, by omega⟩
  have hl : ((range k).flatMap fun i => List.replicate (c ⟨x, out, i⟩) (ds.getD i 0)).length =
      posC c ⟨x, out, k⟩ := by simp [List.length_flatMap, posC]
  unfold growC
  rw [hm, List.range_add, List.flatMap_append, List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
    List.range_add, List.map_append, List.flatMap_append, Nat.add_sub_cancel_left]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem growC_legs {β : Type} (c : Port → ℕ) (x : ℕ) (out : Bool) (ds : List ℕ) (g : ℕ → β) :
    (range (growC c x out ds).length).map g = (range ds.length).flatMap fun k =>
      (range (c ⟨x, out, k⟩)).map fun i => g (posC c ⟨x, out, k⟩ + i) := by
  have hl : (growC c x out ds).length = wsum (fun i => c ⟨x, out, i⟩) ds.length := by
    simp [growC, List.length_flatMap, wsum]
  rw [hl, ← range_blocks, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [List.map_map]
  rfl

section port

variable {I : ℕ → ℕ → ℕ} (h : FlatF F) (hI : IdOK I (inBoxes F.base.boxes) n F.base)
  (hK : ∀ x ∈ F.base.nodes.map (·.id), ∀ j < F.cn n x, ∀ a i k, F.J I x j < F.pid n a i k)
  (hN : (F.famExpand n).nodes =
      (F.base.nodes.flatMap fun x => (range (F.cn n x.id)).map (F.nodeC n I x)) ++
        F.pairs.zipIdx.flatMap (fun q => F.pairNodes n q.2 q.1))

theorem pid_inj {a b j k j' k' : ℕ} (e : F.pid n a j k = F.pid n b j' k') :
    a = b ∧ j = j' ∧ k = k' := by
  unfold pid at e
  have h1 : Nat.pair a (Nat.pair j k) = Nat.pair b (Nat.pair j' k') := by omega
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h1
  exact h1

/-- The node of the pair `(j, k)` of the `a`-th pair box `p`. -/
def pairN (F : FamDiagram) (n a : ℕ) (p : DPair) (j k : ℕ) : DNode :=
  { p.node with id := F.pid n a j k, ph := ixAt n F.ph p.node.id (k - j) p.node.ph,
                dim := ixAt n F.dim p.node.id (k - j) p.node.dim }

include hN in
theorem mem_nodes {y : DNode} : y ∈ (F.famExpand n).nodes ↔
    (∃ x ∈ F.base.nodes, ∃ j < F.cn n x.id, y = F.nodeC n I x j) ∨
      ∃ q ∈ F.pairs.zipIdx, ∃ r ∈ jk n, y = F.pairN n q.2 q.1 r.1 r.2 := by
  rw [hN]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, pairNodes]
  constructor
  · rintro (⟨x, hx, j, hj, rfl⟩ | ⟨q, hq, r, hr, rfl⟩)
    · exact Or.inl ⟨x, hx, j, hj, rfl⟩
    · exact Or.inr ⟨q, hq, r, hr, rfl⟩
  · rintro (⟨x, hx, j, hj, rfl⟩ | ⟨q, hq, r, hr, rfl⟩)
    · exact Or.inl ⟨x, hx, j, hj, rfl⟩
    · exact Or.inr ⟨q, hq, r, hr, rfl⟩

include h hI hK hN in
theorem portDim_emb {l : Leg} (hl : l ∈ F.endsF n) :
    (F.famExpand n).portDim (F.emb n I l) = F.flegDim n l := by
  have hok := mem_ok h hl
  cases l with
  | c p j i =>
    obtain ⟨hp, hj, hi⟩ := hok
    obtain ⟨x, hx, hxp, hpos⟩ := h.valid p hp
    have hf : (F.famExpand n).nodes.find? (fun y => decide (y.id = (F.emb n I (.c p j i)).node)) =
        some (F.nodeC n I x j) := by
      refine find?_unique _ _ _ ((mem_nodes hN).2 (Or.inl ⟨x, hx, j, by rw [hxp]; exact hj, rfl⟩))
        (by simp [emb, nodeC, hxp]) fun y hy he => ?_
      have he : y.id = F.J I p.node j := of_decide_eq_true he
      rcases (mem_nodes hN).1 hy with ⟨x', hx', j', hj', rfl⟩ | ⟨q, hq, r, hr, rfl⟩
      · have he : F.J I x'.id j' = F.J I p.node j := he
        rw [← hxp] at he hj
        obtain ⟨e1, rfl⟩ := J_inj h.base hI (List.mem_map_of_mem hx') (List.mem_map_of_mem hx) hj' hj he
        rw [List.inj_on_of_nodup_map h.base.ids hx' hx e1]
      · have := hK _ (valid_id h hp) j hj q.2 r.1 r.2
        have he : F.pid n q.2 r.1 r.2 = F.J I p.node j := he
        omega
    have hb : F.base.portDim p = if p.out then x.outs.getD p.pos 0 else x.ins.getD p.pos 0 := by
      unfold portDim
      rw [find?_unique _ _ x hx (by simp [hxp]) fun y hy he => ?_]
      simp only [decide_eq_true_eq] at he
      exact List.inj_on_of_nodup_map h.base.ids hy hx (he.trans hxp.symm)
    unfold portDim
    rw [hf]
    simp only [flegDim, dimC, hb]
    obtain ⟨a, o, b⟩ := p
    simp only at hxp hpos hi hb ⊢
    subst hxp
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hpos ⊢
      show (F.side n x.id j false x.ins).getD (posC (F.cnt n j) ⟨x.id, false, b⟩ + i) 0 = _
      unfold side
      rw [growC_getD _ _ _ _ (by simpa using hpos) hi, List.getD_eq_getElem _ _ (by simpa using hpos)]
      simp
    · simp only [ite_true] at hpos ⊢
      show (F.side n x.id j true x.outs).getD (posC (F.cnt n j) ⟨x.id, true, b⟩ + i) 0 = _
      unfold side
      rw [growC_getD _ _ _ _ (by simpa using hpos) hi, List.getD_eq_getElem _ _ (by simpa using hpos)]
      simp
  | f a j k out =>
    have hq : ∃ p, (p, a) ∈ F.pairs.zipIdx := by
      rw [endsF_parts] at hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨p, -, e⟩ := bnd_key hl; exact absurd e (by simp [Leg.key])
      rcases List.mem_append.1 hl with hl | hl
      · rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨w, -, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨j, -, hl⟩ := List.mem_flatMap.1 hl
          simp at hl
        · obtain ⟨w, -, hl⟩ := List.mem_flatMap.1 hl
          rcases link_mem hl with ⟨j, -, e⟩ | ⟨j, -, e⟩ | e | e <;> simp at e
      · obtain ⟨q, hq, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨j', k', -, -, e | e | e | e⟩ := pair_mem.1 hl <;>
          simp only [Leg.f.injEq, reduceCtorEq] at e
        · obtain ⟨rfl, -⟩ := e; exact ⟨q.1, hq⟩
        · obtain ⟨rfl, -⟩ := e; exact ⟨q.1, hq⟩
    obtain ⟨p, hq⟩ := hq
    obtain ⟨hq1, hq2⟩ := mem_zipIdx' hq
    have hf : (F.famExpand n).nodes.find? (fun y => decide (y.id = (F.emb n I (.f a j k out)).node)) =
        some (F.pairN n a p j k) := by
      refine find?_unique _ _ _ ((mem_nodes hN).2 (Or.inr ⟨_, hq, (j, k), (fmem_jk n).2 hok, rfl⟩))
        (by simp [emb, pairN]) fun y hy he => ?_
      have he : y.id = F.pid n a j k := of_decide_eq_true he
      rcases (mem_nodes hN).1 hy with ⟨x', hx', j', hj', rfl⟩ | ⟨q, hq', r, hr, rfl⟩
      · have := hK _ (List.mem_map_of_mem hx') j' hj' a j k
        have he : F.J I x'.id j' = F.pid n a j k := he
        omega
      · obtain ⟨e1, e2, e3⟩ := pid_inj he
        have h1 := (mem_zipIdx' hq').1
        rw [e1, hq1] at h1
        have h1 := Option.some.inj h1
        rw [← h1, e1, e2, e3]
    unfold portDim
    rw [hf]
    simp only [flegDim, hq1, emb, pairN]
    cases out <;> rfl

end port

/-! ## The sum -/

open Classical in
/-- The values of the ports of the expansion. -/
noncomputable def portV (F : FamDiagram) (n : ℕ) (I : ℕ → ℕ → ℕ) (u : Port → ℕ → ℕ → ℕ) (q : Port) : ℕ :=
  if h : ∃ l, l ∈ F.endsF n ∧ F.emb n I l = q then F.lv u h.choose else 0

theorem prod_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The entry of the expansion as the sum over `S` of the weights of the assignments `v a`. -/
theorem fam_eval (h : FlatF F) (n : ℕ) (E : Env) (σ : ℕ → ℕ) {α : Type} (S : Finset α)
    (v : α → Port → ℕ → ℕ → ℕ) (hc : ∀ a ∈ S, F.Cons n E σ (v a))
    (hs : ∀ u, F.Cons n E σ u → F.Weight n E u ≠ 0 →
      ∃ a ∈ S, ∀ p j i, Leg.Ok F n (.c p j i) → u p j i = v a p j i)
    (hinj : ∀ a ∈ S, ∀ b ∈ S,
      (∀ p j i, Leg.Ok F n (.c p j i) → v a p j i = v b p j i) → a = b) :
    (F.famExpand n).eval E σ = ∑ a ∈ S, F.Weight n E (v a) := by
  obtain ⟨I, hI, hK, hN, hW, hB⟩ := famExpand_flat h n
  have hci := fun u => cons_iff (F := F) (n := n) E σ u
  have hends : (F.famExpand n).endsL = (F.endsF n).map (F.emb n I) := by
    unfold Diagram.endsL endsF
    rw [hW, hB, List.map_append, List.map_flatMap, List.flatMap_map]
    rfl
  have hinjE : ∀ a ∈ F.endsF n, ∀ b ∈ F.endsF n, F.emb n I a = F.emb n I b → a = b :=
    fun a ha b hb e => emb_inj h hI hK (mem_ok h ha) (mem_ok h hb) e
  have hnd : (F.famExpand n).endsL.Nodup := by
    rw [hends]; exact (endsF_nodup h).map_on hinjE
  have hV : ∀ u, ∀ l ∈ F.endsF n, F.portV n I u (F.emb n I l) = F.lv u l := fun u l hl => by
    have hex : ∃ m, m ∈ F.endsF n ∧ F.emb n I m = F.emb n I l := ⟨l, hl, rfl⟩
    unfold portV
    rw [dif_pos hex, hinjE _ hex.choose_spec.1 _ hl hex.choose_spec.2]
  have hbm : ∀ l ∈ F.bndL n, l ∈ F.endsF n := fun l hl => List.mem_append_left _ hl
  have hwm : ∀ w ∈ F.wiresL n, w.1 ∈ F.endsF n ∧ w.2 ∈ F.endsF n := fun w hw =>
    ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp [ends2]⟩),
      List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, by simp [ends2]⟩)⟩
  -- the consistency of an assignment of legs is that of its ports
  have hCD : ∀ U : Port → ℕ, ∀ u, (∀ l ∈ F.endsF n, U (F.emb n I l) = F.lv u l) →
      (F.Cons n E σ u ↔ (F.famExpand n).ConsD E σ U) := fun U u hU => by
    rw [hci u]
    unfold ConsD
    refine and_congr ⟨fun h1 m hm => ?_, fun h1 m hm => ?_⟩ ⟨fun h2 w hw => ?_, fun h2 w hw => ?_⟩
    · have hm' : m < (F.bndL n).length := by rw [hB] at hm; simpa using hm
      have : (F.famExpand n).bnd[m] = F.emb n I (F.bndL n)[m] := by simp [hB]
      rw [this, hU _ (hbm _ (List.getElem_mem hm')), h1 m hm']
    · have hm' : m < (F.famExpand n).bnd.length := by rw [hB]; simpa using hm
      have : (F.famExpand n).bnd[m] = F.emb n I (F.bndL n)[m] := by simp [hB]
      have h1 := h1 m hm'
      rwa [this, hU _ (hbm _ (List.getElem_mem hm))] at h1
    · rw [hW] at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
      obtain ⟨m1, m2⟩ := hwm w' hw'
      rw [hU _ m1, hU _ m2, portDim_emb h hI hK hN m1]
      exact h2 w' hw'
    · obtain ⟨m1, m2⟩ := hwm w hw
      have := h2 (F.emb n I w.1, F.emb n I w.2) (by rw [hW]; exact List.mem_map.2 ⟨w, hw, rfl⟩)
      rwa [hU _ m1, hU _ m2, portDim_emb h hI hK hN m1] at this
  have hside : ∀ U : Port → ℕ, ∀ u, (∀ l ∈ F.endsF n, U (F.emb n I l) = F.lv u l) →
      ∀ x ∈ F.base.nodes, ∀ j < F.cn n x.id, ∀ out,
      (range (F.side n x.id j out (if out then x.outs else x.ins)).length).map
        (fun k => U ⟨F.J I x.id j, out, k⟩) =
          F.sideV n u x.id out (if out then x.outs else x.ins).length j := by
    intro U u hU x hx j hj out
    unfold side
    rw [growC_legs]
    simp only [List.length_map, List.length_range, sideV]
    refine List.flatMap_congr fun k hk => ?_
    have hk := List.mem_range.1 hk
    refine List.map_congr_left fun i hi => ?_
    have hu : (⟨x.id, out, k⟩ : Port) ∈ F.used := by
      cases out
      · exact (h.cover x hx).2 k hk
      · exact (h.cover x hx).1 k hk
    exact hU _ (ok_mem h ⟨hu, hj, List.mem_range.1 hi⟩)
  have hpm : ∀ q ∈ F.pairs.zipIdx, ∀ r ∈ jk n, ∀ out, Leg.f q.2 r.1 r.2 out ∈ F.endsF n := by
    intro q hq r hr out
    rw [endsF_parts]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, ?_⟩))
    obtain ⟨h1, h2⟩ := (fmem_jk n).1 (show (r.1, r.2) ∈ jk n from hr)
    rw [pair_mem]
    exact ⟨r.1, r.2, h1, h2, by cases out <;> simp⟩
  have hprod : ∀ U : Port → ℕ, ∀ u, (∀ l ∈ F.endsF n, U (F.emb n I l) = F.lv u l) →
      ((F.famExpand n).nodes.map fun x => val E id (x.node U)).prod = F.Weight n E u := by
    intro U u hU
    rw [hN, List.map_append, List.prod_append, prod_flatMap, prod_flatMap]
    unfold Weight
    congr 1
    · refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
      rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
      have hj := List.mem_range.1 hj
      have e1 := hside U u hU x hx j hj true
      have e2 := hside U u hU x hx j hj false
      simp only [ite_true, Bool.false_eq_true, ite_false] at e1 e2
      simp only [Function.comp, DNode.node, nodeC, nodeW, e1, e2]
    · have hz : F.pairs = F.pairs.zipIdx.map Prod.fst := by simp
      conv_rhs => rw [hz, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨hq1, hq2⟩ := mem_zipIdx' hq
      obtain ⟨-, -, o1, i1⟩ := h.pair _ hq2
      simp only [Function.comp, pairNodes, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
      have e1 := hU _ (hpm q hq r hr true)
      have e2 := hU _ (hpm q hq r hr false)
      simp only [emb, lv, hq1, ite_true, Bool.false_eq_true, ite_false] at e1 e2
      simp only [Function.comp, DNode.node, o1, i1, List.range_one, List.map_cons, List.map_nil,
        e1, e2, pairW]
  have hlvU : ∀ U, (F.famExpand n).ConsD E σ U → ∀ l ∈ F.endsF n,
      U (F.emb n I l) = F.lv (fun p j i => U (F.emb n I (.c p j i))) l := by
    intro U hU l hl
    cases l with
    | c p j i => rfl
    | f a j k out =>
      have hok := mem_ok h hl
      have hex : ∃ q ∈ F.pairs.zipIdx, q.2 = a := by
        rw [endsF_parts] at hl
        rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨p, -, e⟩ := bnd_key hl; exact absurd e (by simp [Leg.key])
        rcases List.mem_append.1 hl with hl | hl
        · rcases List.mem_append.1 hl with hl | hl
          · obtain ⟨w, -, hl⟩ := List.mem_flatMap.1 hl
            obtain ⟨j, -, hl⟩ := List.mem_flatMap.1 hl
            simp at hl
          · obtain ⟨w, -, hl⟩ := List.mem_flatMap.1 hl
            rcases link_mem hl with ⟨j, -, e⟩ | ⟨j, -, e⟩ | e | e <;> simp at e
        · obtain ⟨q, hq, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨j', k', -, -, e | e | e | e⟩ := pair_mem.1 hl <;>
            simp only [Leg.f.injEq, reduceCtorEq] at e
          · exact ⟨q, hq, e.1.symm⟩
          · exact ⟨q, hq, e.1.symm⟩
      obtain ⟨q, hq, rfl⟩ := hex
      obtain ⟨hq1, hq2⟩ := mem_zipIdx' hq
      have hm : ∀ w ∈ [((.c q.1.left j (k - j - 1), .f q.2 j k false) : Leg × Leg),
          (.f q.2 j k true, .c q.1.right k j)], w ∈ F.wiresL n := fun w hw =>
        List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq,
          List.mem_flatMap.2 ⟨(j, k), (fmem_jk n).2 hok, hw⟩⟩)
      have hUw : ∀ w ∈ F.wiresL n, U (F.emb n I w.1) = U (F.emb n I w.2) := fun w hw =>
        (hU.2 (F.emb n I w.1, F.emb n I w.2) (by rw [hW]; exact List.mem_map.2 ⟨w, hw, rfl⟩)).1
      have e1 := hUw _ (hm _ List.mem_cons_self)
      have e2 := hUw _ (hm _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [lv, hq1]
      cases out
      · simp only [Bool.false_eq_true, ite_false]; exact e1.symm
      · simp only [ite_true]; exact e2
  rw [eval_param hnd E σ S (fun a => F.portV n I (v a))]
  · exact Finset.sum_congr rfl fun a _ => hprod _ _ (hV (v a))
  · intro y hy
    rw [hends]
    rcases (mem_nodes hN).1 hy with ⟨x, hx, j, hj, rfl⟩ | ⟨q, hq, r, hr, rfl⟩
    · have key : ∀ out k, k < (F.side n x.id j out (if out then x.outs else x.ins)).length →
          (⟨F.J I x.id j, out, k⟩ : Port) ∈ (F.endsF n).map (F.emb n I) := by
        intro out k hk
        have hk' : (⟨F.J I x.id j, out, k⟩ : Port) ∈
            (range (F.side n x.id j out (if out then x.outs else x.ins)).length).map
              fun k => (⟨F.J I x.id j, out, k⟩ : Port) :=
          List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
        unfold side at hk'
        rw [growC_legs] at hk'
        obtain ⟨m, hm, hk'⟩ := List.mem_flatMap.1 hk'
        obtain ⟨i, hi, e⟩ := List.mem_map.1 hk'
        have hm : m < (if out then x.outs else x.ins).length := by simpa using hm
        have hu : (⟨x.id, out, m⟩ : Port) ∈ F.used := by
          cases out
          · exact (h.cover x hx).2 m hm
          · exact (h.cover x hx).1 m hm
        exact List.mem_map.2 ⟨.c ⟨x.id, out, m⟩ j i, ok_mem h ⟨hu, hj, List.mem_range.1 hi⟩, e⟩
      exact ⟨fun k hk => key true k hk, fun k hk => key false k hk⟩
    · obtain ⟨-, hq2⟩ := mem_zipIdx' hq
      obtain ⟨-, -, o1, i1⟩ := h.pair _ hq2
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hk : k < q.1.node.outs.length := hk
        rw [o1] at hk
        obtain rfl : k = 0 := by omega
        exact List.mem_map.2 ⟨_, hpm q hq r hr true, rfl⟩
      · have hk : k < q.1.node.ins.length := hk
        rw [i1] at hk
        obtain rfl : k = 0 := by omega
        exact List.mem_map.2 ⟨_, hpm q hq r hr false, rfl⟩
  · exact fun a ha => (hCD _ _ (hV (v a))).1 (hc a ha)
  · intro U hU hne
    have hlu := hlvU U hU
    rw [hprod U _ hlu] at hne
    obtain ⟨a, ha, hag⟩ := hs _ ((hCD U _ hlu).2 hU) hne
    refine ⟨a, ha, fun p hp => ?_⟩
    rw [hends] at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
    rw [hV _ l hl, hlu l hl]
    have hok := mem_ok h hl
    cases l with
    | c p j i => exact hag p j i hok
    | f b j k out =>
      cases hb : F.pairs[b]? with
      | none => simp only [lv, hb]
      | some p =>
        have hp : p ∈ F.pairs := List.mem_of_getElem? hb
        obtain ⟨s1, s2, -, -⟩ := h.pair p hp
        obtain ⟨h1, h2⟩ := hok
        have e1 := hag p.right k j ⟨(pair_used hp).2, by rw [cn_in s2]; omega, by
          rw [fcnt_right h p hp]; exact h1⟩
        have e2 := hag p.left j (k - j - 1) ⟨(pair_used hp).1, by rw [cn_in s1]; omega, by
          rw [fcnt_left p hp]; omega⟩
        simp only [lv, hb]
        cases out
        · simpa using e2
        · simpa using e1
  · intro a ha b hb he
    refine hinj a ha b hb fun p j i hok => ?_
    have hm := ok_mem h hok
    have := he (F.emb n I (.c p j i)) (by rw [hends]; exact List.mem_map.2 ⟨_, hm, rfl⟩)
    rwa [hV _ _ hm, hV _ _ hm] at this

end FamDiagram

end ArchytasZX
