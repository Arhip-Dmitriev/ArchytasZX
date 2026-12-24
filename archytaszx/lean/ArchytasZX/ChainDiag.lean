/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BridgeChunk
import ArchytasZX.ChainInduct
import ArchytasZX.EqualLabs

/-!
# Diagrams of a chain's instance

`TreeBr` lists the checks that a diagram `D` is the network `C` with its labels read through the
tree `t`: the boundary and wires of `D` packed, its node ids distinct, its nodes those of `C` in
order with each leg at its label's value, the summed labels of `C` at `off, off + 1, …`, its
boundary labels at distinct slots, and as many keys in `t` as labels. `chain_diagrams` carries
an equation of two networks to their diagrams.
-/

namespace ArchytasZX
namespace DBridge

open KRec

/-! ## Trees -/

/-- `t.get x`. -/
noncomputable def getT (t : MapT) (x : ℕ) : Option ℕ :=
  MapT.rec (motive := fun _ => Option ℕ) none
    (fun _ k v _ il ir => ifK (Nat.blt x k) il (ifK (Nat.blt k x) ir (some v))) t

theorem getT_eq (t : MapT) (x : ℕ) : getT t x = t.get x := by
  induction t with
  | nil => rfl
  | node l k v r il ir =>
    rw [MapT.get, ← il, ← ir, ← ifK_eq, ← ifK_eq]
    rfl

/-- The keys in order. -/
def keysT : MapT → List ℕ
  | .nil => []
  | .node l k _ r => keysT l ++ k :: keysT r

/-- The number of keys. -/
noncomputable def sizeT (t : MapT) : ℕ :=
  MapT.rec (motive := fun _ => ℕ) 0 (fun _ _ _ _ il ir => Nat.succ (Nat.add il ir)) t

theorem sizeT_eq (t : MapT) : sizeT t = (keysT t).length := by
  induction t with
  | nil => rfl
  | node l k v r il ir =>
    rw [keysT, List.length_append, List.length_cons, ← il, ← ir]
    rfl

theorem mem_keysT {t : MapT} {x v : ℕ} (h : t.get x = some v) : x ∈ keysT t := by
  induction t with
  | nil => simp [MapT.get] at h
  | node l k w r il ir =>
    rw [MapT.get] at h
    rw [keysT, List.mem_append, List.mem_cons]
    cases h1 : x.blt k with
    | true => rw [h1, Bool.cond_true] at h; exact .inl (il h)
    | false =>
      cases h2 : k.blt x with
      | true => rw [h1, h2, Bool.cond_false, Bool.cond_true] at h; exact .inr (.inr (ir h))
      | false =>
        have a : ¬ x < k := by simpa [← Bool.not_eq_true, Nat.blt_eq] using h1
        have b : ¬ k < x := by simpa [← Bool.not_eq_true, Nat.blt_eq] using h2
        exact .inr (.inl (by omega))

/-- `f` at the value of `x`, false off the keys. -/
noncomputable def atT (t : MapT) (x : ℕ) (f : ℕ → Bool) : Bool :=
  Option.rec false (fun v => f v) (getT t x)

theorem atT_ok {t : MapT} {x : ℕ} {f : ℕ → Bool} (h : atT t x f = true) :
    x ∈ keysT t ∧ f (t.app x) = true := by
  unfold atT at h
  rw [getT_eq] at h
  cases e : t.get x with
  | none => rw [e] at h; exact absurd h Bool.false_ne_true
  | some v =>
    rw [e] at h
    exact ⟨mem_keysT e, by rw [MapT.app, e]; exact h⟩

/-! ## The checks -/

/-- `f v`, `v` evaluated first. -/
noncomputable def forceK {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun k _ => f (Nat.succ k)) v

theorem forceK_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceK v f = f v := by cases v <;> rfl

/-- The nodes are those of `ms` in order. -/
noncomputable def goU (P : ℕ) (f : ℕ → ℕ → Bool) (ns : List DNode) : List Node → Bool :=
  List.rec (motive := fun _ => List Node → Bool) (fun ms => List.rec true (fun _ _ _ => false) ms)
    (fun n _ ih ms => List.rec false (fun m ms _ => andK (nodeL P f n m) (ih ms)) ms) ns

theorem goU_cons (P : ℕ) (f : ℕ → ℕ → Bool) (n : DNode) (ns : List DNode) (m : Node)
    (ms : List Node) : goU P f (n :: ns) (m :: ms) = (nodeL P f n m && goU P f ns ms) :=
  andK_eq _ _

theorem goU_ok (P : ℕ) (f : ℕ → ℕ → Bool) : ∀ (ns : List DNode) (ms : List Node),
    goU P f ns ms = true → ms.length = ns.length ∧
      ∀ i (hi : i < ns.length) (hj : i < ms.length), nodeL P f ns[i] ms[i] = true
  | [], [], _ => ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | n :: ns, m :: ms, h => by
    rw [goU_cons, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := goU_ok P f ns ms h.2
    refine ⟨by simp [i1], fun i hi hj => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => simpa using i2 i (by simpa using hi) (by simpa using hj)

/-- The nodes have `s` legs. -/
noncomputable def goS (ns : List DNode) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun s => Nat.beq s 0)
    (fun n _ ih s => andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) s)
      (forceK (Nat.sub s (Nat.add (lenK n.outs) (lenK n.ins))) ih)) ns

theorem goS_ok : ∀ (ns : List DNode) (s : ℕ), goS ns s = true →
    (ns.map fun n => n.outs.length + n.ins.length).sum = s
  | [], s, h => by
    have : Nat.beq s 0 = true := h
    rw [Nat.beq_eq] at this
    simp [this]
  | n :: ns, s, h => by
    have h' : andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) s)
      (forceK (Nat.sub s (Nat.add (lenK n.outs) (lenK n.ins))) (goS ns)) = true := h
    rw [andK_eq, forceK_eq, Bool.and_eq_true, Nat.ble_eq, lenK_eq, lenK_eq] at h'
    have ih := goS_ok ns _ h'.2
    have h1 : n.outs.length + n.ins.length ≤ s := h'.1
    rw [List.map_cons, List.sum_cons, ih]
    show _ + (s - (n.outs.length + n.ins.length)) = s
    omega

/-- The labels are at `a, a + 1, …` up to `b`. -/
noncomputable def goI (t : MapT) (b : ℕ) (ls : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.beq a b)
    (fun l _ ih a => andK (atT t l fun v => Nat.beq v a) (forceK (Nat.succ a) ih)) ls

theorem goI_ok (t : MapT) (b : ℕ) : ∀ (ls : List ℕ) (a : ℕ), goI t b ls a = true →
    a + ls.length = b ∧ (∀ l ∈ ls, l ∈ keysT t) ∧ ls.map t.app = List.range' a ls.length
  | [], a, h => by
    have : Nat.beq a b = true := h
    rw [Nat.beq_eq] at this
    exact ⟨this, by simp, rfl⟩
  | l :: ls, a, h => by
    have h' : andK (atT t l fun v => Nat.beq v a) (forceK (Nat.succ a) (goI t b ls)) = true := h
    rw [andK_eq, forceK_eq, Bool.and_eq_true] at h'
    obtain ⟨i1, i2, i3⟩ := goI_ok t b ls _ h'.2
    obtain ⟨j1, j2⟩ := atT_ok h'.1
    rw [Nat.beq_eq] at j2
    refine ⟨by rw [List.length_cons]; omega, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact j1
      · exact i2 x hx
    · rw [List.map_cons, List.length_cons, List.range'_succ, j2, i3]

/-- The labels are at distinct slots below `nb`, none in the mask `m`. -/
noncomputable def goV (t : MapT) (nb : ℕ) (ls : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun l _ ih m => atT t l fun v => andK (Nat.blt v nb) (andK (notK (Nat.testBit m v))
      (forceK (m ||| 2 ^ v) ih))) ls

theorem goV_ok (t : MapT) (nb : ℕ) : ∀ (ls : List ℕ) (m : ℕ), goV t nb ls m = true →
    (∀ l ∈ ls, l ∈ keysT t ∧ t.app l < nb ∧ m.testBit (t.app l) = false) ∧ (ls.map t.app).Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | l :: ls, m, h => by
    have h' : atT t l (fun v => andK (Nat.blt v nb) (andK (notK (Nat.testBit m v))
      (forceK (m ||| 2 ^ v) (goV t nb ls)))) = true := h
    obtain ⟨j1, j2⟩ := atT_ok h'
    simp only [andK_eq, notK_eq, forceK_eq, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at j2
    obtain ⟨k1, k2, k3⟩ := j2
    obtain ⟨i1, i2⟩ := goV_ok t nb ls _ k3
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨j1, k1, k2⟩
      · obtain ⟨a, b, c⟩ := i1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at c
        exact ⟨a, b, c.1⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, i2⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have c := (i1 x hx).2.2
      rw [e, Nat.testBit_or, Nat.testBit_two_pow] at c
      simp at c

/-- `f` at a label's value. -/
noncomputable def treeL (t : MapT) (f : ℕ → ℕ → Bool) (l q : ℕ) : Bool := atT t l fun v => f v q

theorem legsL_tree (t : MapT) (f : ℕ → ℕ → Bool) : ∀ (q : ℕ) (ds ls : List ℕ),
    legsL (treeL t f) q ds ls = true →
      (∀ l ∈ ls, l ∈ keysT t) ∧ legsL f q ds (ls.map t.app) = true
  | _, [], [], _ => ⟨by simp, rfl⟩
  | _, [], _ :: _, h => absurd h Bool.false_ne_true
  | _, _ :: _, [], h => absurd h Bool.false_ne_true
  | q, d :: ds, l :: ls, h => by
    rw [legsL_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨j1, j2⟩ := atT_ok h.2.1
    obtain ⟨i1, i2⟩ := legsL_tree t f (q + 1) ds ls h.2.2
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact j1
      · exact i1 x hx
    · rw [List.map_cons, legsL_cons, h.1, j2, i2]
      rfl

theorem nodeL_tree {P : ℕ} {t : MapT} {f : ℕ → ℕ → Bool} {n : DNode} {m : Node}
    (h : nodeL P (treeL t f) n m = true) :
    (∀ l ∈ m.labels, l ∈ keysT t) ∧ nodeL P f n (m.rename t.app) = true := by
  simp only [nodeL, andK_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨a1, a2⟩ := legsL_tree t f _ _ _ h6
  obtain ⟨b1, b2⟩ := legsL_tree t f _ _ _ h7
  refine ⟨fun l hl => ?_, ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact a1 l hl
    · exact b1 l hl
  · simp only [nodeL, andK_eq, Bool.and_eq_true, Node.rename]
    exact ⟨h1, h2, h3, h4, h5, a2, b2⟩

/-! ## The bridge -/

/-- `D` is `C` with its labels read through `t`. -/
structure TreeBr (P K B : ℕ) (cs : List ℕ) (BK off nb W M : ℕ) (C : Net) (t : MapT)
    (D : Diagram) : Prop where
  slots : goB P K D.bnd BK = true
  nbnd : D.bnd.length = nb
  above : nb ≤ off
  bound : off + W ≤ M
  wires : WC P K B cs W D.wires
  ids : nodupB (D.nodes.map (·.id)) 0 = true
  legs : goS D.nodes (nb + 2 * W) = true
  nodes : goU P (treeL t (legL K off nb W B BK cs)) D.nodes C.nodes = true
  int : goI t (off + W) C.int off = true
  bnd : goV t nb C.bnd 0 = true
  len : Nat.beq C.bnd.length nb = true
  size : Nat.beq (sizeT t) (nb + W) = true

/-- `bridgeD` from its parts, the node ids distinct, no check of the port keys. -/
theorem bridgeN_ok (P K b off WB T : ℕ) (D : Diagram) (N : Net) (L : List (ℕ × ℕ))
    (hoff : D.bnd.length ≤ off) (hid : (D.nodes.map (·.id)).Nodup)
    (hP : ∀ n ∈ D.nodes, n.outs.length ≤ P ∧ n.ins.length ≤ P)
    (hpos : ∀ p ∈ ends D, p.pos < P ∧ pkey P p < 2 ^ K) (hW : packW P K D.wires = WB)
    (hc : (D.nodes.map fun n => n.outs.length + n.ins.length).sum = (ends D).length)
    (hl : labsOK b T D.bnd.length off D.wires.length L = true)
    (hi : N.int = (List.range D.wires.length).map (off + ·))
    (hb : N.bnd = List.range D.bnd.length) (hlen : N.nodes.length = D.nodes.length)
    (hn : (D.nodes.zip N.nodes).all (fun q => nodeOKD P K b off WB T D q.1 q.2) = true) :
    bridgeD P K b off WB T D N L = true := by
  have hsub := legs_sub P K b off WB T D N hP hpos hW hlen hn
  have hnd := ends_nodup D hid hsub hc
  have hnk : ((ends D).map (pkey P)).Nodup :=
    List.Nodup.map_on (fun p hp q hq e => pkey_inj P p q (hpos p hp).1 (hpos q hq).1 e) hnd
  have hP' : D.nodes.all (fun n => decide (n.outs.length ≤ P) && decide (n.ins.length ≤ P)) =
      true := by simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hP
  have hk : (ends D).all (fun p => decide (p.pos < P) && decide (pkey P p < 2 ^ K)) = true := by
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hpos
  unfold bridgeD
  simp only [hoff, nodupB_of _ 0 hid (by simp), hP', hk, nodupB_of _ 0 hnk (by simp), hW, hc, hl,
    hi, hb, hlen, hn, decide_true, beq_self_eq_true, Bool.and_self]

variable {P K B BK off nb W M : ℕ} {cs : List ℕ} {C : Net} {t : MapT} {D : Diagram}

/-- The network `D` is read as. -/
def treeN (off nb W : ℕ) (C : Net) (t : MapT) : Net :=
  ⟨C.nodes.map (Node.rename t.app), (List.range W).map (off + ·), List.range nb⟩

theorem TreeBr.toNet (h : TreeBr P K B cs BK off nb W M C t D) :
    D.check (labs0 M) off = true ∧ D.toNet off = treeN off nb W C t := by
  obtain ⟨u1, u2⟩ := goU_ok _ _ _ _ h.nodes
  have hends : (ends D).length = nb + 2 * W := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, h.nbnd, h.wires.len]
  have hnode : ∀ i (hi : i < D.nodes.length) (hj : i < C.nodes.length),
      nodeL P (legL K off nb W B BK cs) D.nodes[i] (C.nodes[i].rename t.app) = true :=
    fun i hi hj => (nodeL_tree (u2 i hi hj)).2
  refine bridgeD_ok P K 1 off (packW P K D.wires) 0 D _ _ (bridgeN_ok _ _ _ _ _ _ _ _ _
    (h.nbnd ▸ h.above) (nodupB_ok _ 0 h.ids).1 (fun n hn => ?_) (fun p hp => ?_) rfl
    (by rw [goS_ok _ _ h.legs, hends]) ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
    have := nodeL_ok (hnode i hi (by omega))
    exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  · refine portB_ok ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact (goB_ok P K _ _ h.slots).1 p hp
    · obtain ⟨w, hw', hp⟩ := List.mem_flatMap.1 hp
      have := h.wires.rng w hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact this.1
      · exact this.2
  · rw [h.nbnd, h.wires.len]; exact labsOK_labs0 nb off W M h.above h.bound
  · rw [h.wires.len]; rfl
  · rw [h.nbnd]; rfl
  · simp [treeN, u1]
  · refine all_of_get _ _ _ fun i hi hj => ?_
    have hj' : i < C.nodes.length := by simpa [treeN] using hj
    simp only [treeN, List.getElem_map]
    exact nodeOKD_of_nodeL h.slots h.nbnd h.wires _ _ (hnode i hi hj')

/-- The summed and boundary labels are the keys, each at its own value. -/
theorem TreeBr.labels (h : TreeBr P K B cs BK off nb W M C t D) :
    (∀ l ∈ labelsOf C.nodes, l ∈ C.int ++ C.bnd) ∧ ((C.int ++ C.bnd).map t.app).Nodup ∧
      (∀ l ∈ C.int ++ C.bnd, t.app l < off + W) ∧
        C.int.map t.app = (List.range W).map (off + ·) ∧
          (C.bnd.map t.app).Perm (List.range nb) := by
  obtain ⟨i1, i2, i3⟩ := goI_ok _ _ _ _ h.int
  obtain ⟨v1, v2⟩ := goV_ok _ _ _ _ h.bnd
  obtain ⟨u1, u2⟩ := goU_ok _ _ _ _ h.nodes
  have hW : C.int.length = W := by omega
  have hlen : C.bnd.length = nb := by simpa using h.len
  have hsize : (keysT t).length = nb + W := by rw [← sizeT_eq]; simpa using h.size
  have habove := h.above
  have hnd : ((C.int ++ C.bnd).map t.app).Nodup := by
    rw [List.map_append, i3]
    refine List.nodup_append.2 ⟨List.nodup_range', v2, fun x hx y hy e => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
    have := (v1 l hl).2.1
    rw [List.mem_range'_1] at hx
    omega
  have hsub : C.int ++ C.bnd ⊆ keysT t := fun l hl => by
    rcases List.mem_append.1 hl with hl | hl
    · exact i2 l hl
    · exact (v1 l hl).1
  have hperm := ((List.Nodup.of_map _ hnd).subperm hsub).perm_of_length_le (by
    rw [List.length_append]; omega)
  refine ⟨fun l hl => hperm.mem_iff.2 ?_, hnd, fun l hl => ?_, ?_, ?_⟩
  · obtain ⟨n, hn, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
    exact (nodeL_tree (u2 i (by omega) hi)).1 l hl
  · rcases List.mem_append.1 hl with hl | hl
    · have : t.app l ∈ C.int.map t.app := List.mem_map_of_mem hl
      rw [i3, List.mem_range'_1] at this
      omega
    · have := (v1 l hl).2.1
      omega
  · rw [i3, hW, List.range_eq_range', List.map_add_range', Nat.add_zero]
  · have hs : C.bnd.map t.app ⊆ List.range nb := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (v1 l hl).2.1
    exact (v2.subperm hs).perm_of_length_le (by simp [hlen])

/-- `f` on the entries of `S`, `m + x` elsewhere. -/
def extF (S : List ℕ) (f : ℕ → ℕ) (m x : ℕ) : ℕ := if x ∈ S then f x else m + x

theorem extF_mem {S : List ℕ} {f : ℕ → ℕ} {m x : ℕ} (h : x ∈ S) : extF S f m x = f x :=
  ite_eq_left h

theorem extF_injective {S : List ℕ} {f : ℕ → ℕ} {m : ℕ} (h : (S.map f).Nodup)
    (hm : ∀ x ∈ S, f x < m) : Function.Injective (extF S f m) := by
  intro x y e
  unfold extF at e
  split_ifs at e with hx hy hy
  · exact List.inj_on_of_nodup_map h hx hy e
  · have := hm x hx; omega
  · have := hm y hy; omega
  · omega

theorem TreeBr.mapL (h : TreeBr P K B cs BK off nb W M C t D) :
    C.mapL (extF (C.int ++ C.bnd) t.app (off + W)) =
      ⟨C.nodes.map (Node.rename t.app), (List.range W).map (off + ·), C.bnd.map t.app⟩ := by
  obtain ⟨h1, -, -, h4, -⟩ := h.labels
  have hn : ∀ n ∈ C.nodes, n.rename (extF (C.int ++ C.bnd) t.app (off + W)) = n.rename t.app :=
    fun n hn => by
      have key : ∀ l ∈ n.labels, extF (C.int ++ C.bnd) t.app (off + W) l = t.app l :=
        fun l hl => extF_mem (h1 l (List.mem_flatMap.2 ⟨n, hn, hl⟩))
      unfold Node.rename
      rw [List.map_congr_left fun l hl => key l (List.mem_append_left _ hl),
        List.map_congr_left fun l hl => key l (List.mem_append_right _ hl)]
  unfold Net.mapL
  rw [List.map_congr_left hn, ← h4,
    List.map_congr_left fun l hl => extF_mem (List.mem_append_left C.bnd hl),
    List.map_congr_left fun l hl => extF_mem (List.mem_append_right C.int hl)]

/-- Two equal networks have equal diagrams, the boundary labels at the same slots of both. -/
theorem chain_diagrams {P' K' B' BK' off' nb' W' : ℕ} {cs' : List ℕ} {A : Net} {t' : MapT}
    {D' : Diagram} {E : Env} {s s' : ℂ} (h : Equal E s C s' A)
    (hL : ∀ l, labDim E l = E.dimv 0) (b : TreeBr P K B cs BK off nb W M C t D)
    (b' : TreeBr P' K' B' cs' BK' off' nb' W' M A t' D')
    (hf : C.bnd.all (fun x => Nat.beq (t.app x) (t'.app x)) = true) :
    DEqual { E with labs := labs0 M } s D s' D' := by
  obtain ⟨-, n2, n3, -, n5⟩ := b.labels
  obtain ⟨m1, m2, m3, -, m5⟩ := b'.labels
  have hd : ∀ (f : ℕ → ℕ) x, labDim E (f x) = labDim E x := fun f x => by rw [hL, hL]
  have m := Equal.mapL2 E _ _ (extF_injective n2 n3) (extF_injective m2 m3) (hd _) (hd _) h
    (fun x hx => by
      have hx' : x ∈ A.bnd := h.1.mem_iff.1 hx
      rw [extF_mem (List.mem_append_right _ hx), extF_mem (List.mem_append_right _ hx')]
      simpa using List.all_eq_true.1 hf x hx)
    (fun l hl => List.mem_append.1 (m1 l hl))
  rw [b.mapL, b'.mapL] at m
  have m' := (m.reorderL E (A' := treeN off nb W C t) (.refl _) (.refl _) n5).reorder E
    (B' := treeN off' nb' W' A t') (.refl _) (.refl _) m5
  refine DEqual_of_labs (fun l => ?_) b.toNet.1 b'.toNet.1 ?_
  · rw [hL l]
    show E.dimv (((labs0 M).lookup l).getD 0) = _
    rw [lookup_labs0]
  · rw [b.toNet.2, b'.toNet.2]
    exact m'

end DBridge
end ArchytasZX
