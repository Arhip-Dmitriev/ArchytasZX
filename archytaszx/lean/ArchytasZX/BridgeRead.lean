/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BridgeChunk

/-!
# The diagram bridge through read functions

`rdP` reads one entry of a table kept as lists of short numbers. `bridgeF` gives `D.toNet off = N`
and `D.check L off` from one pass each over the boundary, the wires, the nodes and the label list,
the keys of the wires, of the boundary and the dimension index of a label read by the functions
`wf`, `bf` and `df`, on which nothing else is assumed.
-/

namespace ArchytasZX
namespace DBridge

open KRec

/-- `l.getD i []`. -/
noncomputable def getL (l : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

/-- Entry `j` of `b` bits, `64` to a number and `16` numbers to a list. -/
noncomputable def rdP (b : ℕ) (T : List (List ℕ)) (j : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (getK (getL T (Nat.div j 1024)) (Nat.mod (Nat.div j 64) 16))
    (Nat.mul b (Nat.mod j 64))) (2 ^ b)

/-- The place of label `l` in a table of the `nb` boundary slots, then the wires from `off`. -/
noncomputable def slot (nb off l : ℕ) : ℕ := ifK (Nat.blt l off) l (Nat.add (Nat.sub l off) nb)

/-- `f n`, `n` evaluated first. -/
noncomputable def frc {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

theorem frc_eq {α : Type} (n : ℕ) (f : ℕ → α) : frc n f = f n := by cases n <;> rfl

/-- `p` below `n`. -/
noncomputable def allB (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k ih => andK (p k) ih) n

theorem allB_ok {p : ℕ → Bool} : ∀ {n : ℕ}, allB n p = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have h' : (p n && allB n p) = true := by rw [← andK_eq]; exact h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allB_ok h'.2 k hk
    · exact h'.1

/-- The wires from index `j` have their ends in range and the packed keys `wf`. -/
noncomputable def goWF (P K : ℕ) (wf : ℕ → ℕ) (ws : List (Port × Port)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih j => andK (portB P K w.1) (andK (portB P K w.2)
      (andK (Nat.beq (wf j) (Nat.add (pkey P w.1) (Nat.mul (2 ^ K) (pkey P w.2))))
        (frc (Nat.succ j) ih)))) ws

theorem goWF_ok (P K : ℕ) (wf : ℕ → ℕ) : ∀ (ws : List (Port × Port)) (s : ℕ),
    goWF P K wf ws s = true → (∀ w ∈ ws, portB P K w.1 = true ∧ portB P K w.2 = true) ∧
      ∀ j (hj : j < ws.length), wf (s + j) = pkey P ws[j].1 + 2 ^ K * pkey P ws[j].2
  | [], _, _ => ⟨by simp, fun j hj => absurd hj (by simp)⟩
  | w :: ws, s, h => by
    have h' : (portB P K w.1 && (portB P K w.2 && (Nat.beq (wf s) (pkey P w.1 + 2 ^ K * pkey P w.2) &&
        frc (s + 1) (goWF P K wf ws)))) = true := by simp only [← andK_eq]; exact h
    simp only [frc_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    obtain ⟨i1, i2⟩ := goWF_ok P K wf ws _ h4
    refine ⟨fun w' hw' => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact ⟨h1, h2⟩
      · exact i1 w' hw'
    · cases j with
      | zero => simpa using h3
      | succ j =>
        have := i2 j (by simpa using hj)
        rw [show s + (j + 1) = s + 1 + j by omega]
        simpa using this

/-- The ports from index `j` are in range and have the keys `bf`. -/
noncomputable def goBF (P K : ℕ) (bf : ℕ → ℕ) (ps : List Port) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih j => andK (portB P K p) (andK (Nat.beq (bf j) (pkey P p)) (frc (Nat.succ j) ih))) ps

theorem goBF_ok (P K : ℕ) (bf : ℕ → ℕ) : ∀ (ps : List Port) (s : ℕ), goBF P K bf ps s = true →
    (∀ p ∈ ps, portB P K p = true) ∧ ∀ j (hj : j < ps.length), bf (s + j) = pkey P ps[j]
  | [], _, _ => ⟨by simp, fun j hj => absurd hj (by simp)⟩
  | p :: ps, s, h => by
    have h' : (portB P K p && (Nat.beq (bf s) (pkey P p) && frc (s + 1) (goBF P K bf ps))) = true := by
      simp only [← andK_eq]; exact h
    simp only [frc_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨h1, h3, h4⟩ := h'
    obtain ⟨i1, i2⟩ := goBF_ok P K bf ps _ h4
    refine ⟨fun w' hw' => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact h1
      · exact i1 w' hw'
    · cases j with
      | zero => simpa using h3
      | succ j =>
        have := i2 j (by simpa using hj)
        rw [show s + (j + 1) = s + 1 + j by omega]
        simpa using this

/-- The port of key `q` is at label `l`, of dimension index `d`. -/
noncomputable def legF (K off nb W : ℕ) (wf bf df : ℕ → ℕ) (l q d : ℕ) : Bool :=
  andK (Nat.beq (df l) d) (ifK (Nat.blt l off) (andK (Nat.blt l nb) (Nat.beq (bf l) q))
    (andK (Nat.blt (Nat.sub l off) W) (frc (wf (Nat.sub l off)) fun w =>
      orK (Nat.beq (Nat.mod w (2 ^ K)) q) (Nat.beq (Nat.div w (2 ^ K)) q))))

theorem legF_eq (K off nb W : ℕ) (wf bf df : ℕ → ℕ) (l q d : ℕ) : legF K off nb W wf bf df l q d =
    (Nat.beq (df l) d && bif Nat.blt l off then Nat.blt l nb && Nat.beq (bf l) q
      else Nat.blt (l - off) W &&
        (Nat.beq (wf (l - off) % 2 ^ K) q || Nat.beq (wf (l - off) / 2 ^ K) q)) := by
  simp only [legF, andK_eq, orK_eq, ifK_eq, frc_eq]; rfl

/-- The legs of keys `q, q + 1, …` with the dimension indices `ds` at the labels. -/
noncomputable def legsF (f : ℕ → ℕ → ℕ → Bool) (q : ℕ) (ds ls : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ ls => List.rec true (fun _ _ _ => false) ls)
    (fun d _ ih q ls => List.rec false (fun l ls _ => andK (f l q d) (ih (Nat.succ q) ls)) ls) ds q ls

theorem legsF_ok (f : ℕ → ℕ → ℕ → Bool) : ∀ (q : ℕ) (ds ls : List ℕ), legsF f q ds ls = true →
    ls.length = ds.length ∧ ∀ k (hk : k < ls.length), f ls[k] (q + k) (ds.getD k 0) = true
  | _, [], [], _ => ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | _, [], _ :: _, h => absurd h Bool.false_ne_true
  | _, _ :: _, [], h => absurd h Bool.false_ne_true
  | q, d :: ds, l :: ls, h => by
    have h' : (f l q d && legsF f (q + 1) ds ls) = true := by rw [← andK_eq]; exact h
    rw [Bool.and_eq_true] at h'
    obtain ⟨i1, i2⟩ := legsF_ok f (q + 1) ds ls h'.2
    refine ⟨by simp [i1], fun k hk => ?_⟩
    cases k with
    | zero => simpa using h'.1
    | succ k =>
      have := i2 k (by simpa using hk)
      rw [show q + (k + 1) = q + 1 + k by omega]
      simpa using this

/-- The node `m` is `n` with its legs at the labels of `m`. -/
noncomputable def nodeF (P : ℕ) (f : ℕ → ℕ → ℕ → Bool) (n : DNode) (m : Node) : Bool :=
  andK (kindK m.kind n.kind) (andK (Nat.beq m.dim n.dim) (andK (Nat.beq m.ph n.ph)
    (andK (Nat.ble (lenK n.outs) P) (andK (Nat.ble (lenK n.ins) P)
      (andK (legsF f (pkey P ⟨n.id, true, 0⟩) n.outs m.outs)
        (legsF f (pkey P ⟨n.id, false, 0⟩) n.ins m.ins))))))

theorem nodeF_ok {P : ℕ} {f : ℕ → ℕ → ℕ → Bool} {n : DNode} {m : Node} (h : nodeF P f n m = true) :
    m.kind = n.kind ∧ m.dim = n.dim ∧ m.ph = n.ph ∧ n.outs.length ≤ P ∧ n.ins.length ≤ P ∧
      legsF f (pkey P ⟨n.id, true, 0⟩) n.outs m.outs = true ∧
        legsF f (pkey P ⟨n.id, false, 0⟩) n.ins m.ins = true := by
  simp only [nodeF, andK_eq, lenK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨kindK_ok _ _ h.1, h.2⟩

/-- The nodes `ns` are `ms`, their ids increase from `lo`, and they have `s` legs. -/
noncomputable def goNF (P : ℕ) (f : ℕ → ℕ → ℕ → Bool) (ns : List DNode) : List Node → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List Node → ℕ → ℕ → Bool)
    (fun ms _ s => List.rec (Nat.beq s 0) (fun _ _ _ => false) ms)
    (fun n _ ih ms lo s => List.rec false (fun m ms _ => andK (Nat.ble lo n.id)
      (andK (nodeF P f n m) (andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) s)
        (frc (Nat.sub s (Nat.add (lenK n.outs) (lenK n.ins))) (ih ms (Nat.succ n.id)))))) ms) ns

theorem goNF_ok (P : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ∀ (ns : List DNode) (ms : List Node) (lo s : ℕ),
    goNF P f ns ms lo s = true → ms.length = ns.length ∧ (ns.map (·.id)).Pairwise (· < ·) ∧
      (∀ x ∈ ns, lo ≤ x.id) ∧
      (∀ i (hi : i < ns.length) (hj : i < ms.length), nodeF P f ns[i] ms[i] = true) ∧
      (ns.map fun n => n.outs.length + n.ins.length).sum = s
  | [], [], lo, s, h => by
    have : s = 0 := Nat.eq_of_beq_eq_true h
    exact ⟨rfl, by simp, by simp, fun i hi => absurd hi (by simp), by simp [this]⟩
  | [], _ :: _, _, _, h => absurd h Bool.false_ne_true
  | _ :: _, [], _, _, h => absurd h Bool.false_ne_true
  | n :: ns, m :: ms, lo, s, h => by
    have h' : (Nat.ble lo n.id && (nodeF P f n m && (Nat.ble (lenK n.outs + lenK n.ins) s &&
        frc (s - (lenK n.outs + lenK n.ins)) (goNF P f ns ms (n.id + 1))))) = true := by
      simp only [← andK_eq]; exact h
    simp only [frc_eq, lenK_eq, Bool.and_eq_true, Nat.ble_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    obtain ⟨i1, i2, i3, i4, i5⟩ := goNF_ok P f ns ms _ _ h4
    refine ⟨by simp [i1], ?_, fun x hx => ?_, fun i hi hj => ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, i2⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      have := i3 x hx
      omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · have := i3 x hx; omega
    · cases i with
      | zero => simpa using h2
      | succ i => simpa using i4 i (by simpa using hi) (by simpa using hj)
    · rw [List.map_cons, List.sum_cons, i5]
      omega

/-- `L`'s labels increase, the boundary slots and wire labels among them have the index `df`, and
all of them are there. -/
def labsF (df : ℕ → ℕ) (nb off W : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  incrL (L.map Prod.fst) && L.all (fun q => !inQ nb off W q.1 || q.2 == df q.1) &&
    ((L.map Prod.fst).filter (inQ nb off W)).length == nb + W

/-- The entries packed, `b` bits each. -/
def tabL (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ b * tabL b xs

theorem ent_tabL (b : ℕ) : ∀ (xs : List ℕ) (l : ℕ), (∀ x ∈ xs, x < 2 ^ b) → ∀ hl : l < xs.length,
    ent b (tabL b xs) l = xs[l]
  | [], l, _, hl => absurd hl (by simp)
  | x :: xs, 0, h, _ => by
    have := h x List.mem_cons_self
    simp [ent, tabL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  | x :: xs, l + 1, h, hl => by
    have hx := h x List.mem_cons_self
    have ih := ent_tabL b xs l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hl)
    rw [List.getElem_cons_succ, ← ih]
    simp only [ent, tabL]
    rw [show b * (l + 1) = b + b * l by ring, Nat.shiftRight_add]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx,
      Nat.zero_add]

/-- A packed table with the values of `f` below `M`. -/
theorem table_exists (f : ℕ → ℕ) (M : ℕ) : ∃ b T, ∀ l < M, ent b T l = f l := by
  let xs := (List.range M).map f
  refine ⟨xs.sum, tabL xs.sum xs, fun l hl => ?_⟩
  rw [ent_tabL _ xs l (fun x hx => (List.le_sum_of_mem hx).trans_lt Nat.lt_two_pow_self)
    (by simpa [xs] using hl)]
  simp [xs]

theorem legOK_of_legF {P K off nb W : ℕ} {wf bf df : ℕ → ℕ} {D : Diagram}
    (hb : goBF P K bf D.bnd 0 = true) (hbl : D.bnd.length = nb)
    (hw : goWF P K wf D.wires 0 = true) (hwl : D.wires.length = W)
    (p : Port) (hp : p.pos < P) (l d : ℕ) (h : legF K off nb W wf bf df l (pkey P p) d = true) :
    legOK P K off (packW P K D.wires) D p l = true ∧ d = df l ∧ (l < nb ∨ l < off + W) := by
  obtain ⟨b1, b2⟩ := goBF_ok P K bf _ _ hb
  obtain ⟨w1, w2⟩ := goWF_ok P K wf _ _ hw
  rw [legF_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hd, h⟩ := h
  unfold legOK
  by_cases hl : l < off
  · rw [ite_eq_left hl]
    rw [show Nat.blt l off = true by simpa using hl, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : l < D.bnd.length := by omega
    have b3 := b2 l hj
    rw [Nat.zero_add, h2] at b3
    have := pkey_inj P _ _ (portB_ok (b1 _ (List.getElem_mem hj))).1 hp b3.symm
    exact ⟨by simp [List.getElem?_eq_getElem hj, this], hd.symm, .inl h1⟩
  · rw [ite_eq_right hl]
    rw [show Nat.blt l off = false from Bool.eq_false_iff.2 (by simpa using hl), Bool.cond_false] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : l - off < D.wires.length := by rw [hwl]; exact h1
    have hk : ∀ w ∈ D.wires, pkey P w.1 < 2 ^ K ∧ pkey P w.2 < 2 ^ K := fun w hw' =>
      ⟨(portB_ok (w1 w hw').1).2, (portB_ok (w1 w hw').2).2⟩
    have e : (packW P K D.wires >>> (2 * K * (l - off))) % 2 ^ (2 * K) = wf (l - off) := by
      have := w2 _ hj
      rw [Nat.zero_add] at this
      rw [Nat.shiftRight_eq_div_pow, packW_get P K _ _ hj hk, this]
    refine ⟨?_, hd.symm, .inr (by omega)⟩
    simp only [wireHas, e, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨hj, h2⟩

/-- `D.toNet off = N` and `D.check L off` from one pass over each list. -/
theorem bridgeF {P K off nb W : ℕ} (wf bf df : ℕ → ℕ) {D : Diagram} {N : Net} {L : List (ℕ × ℕ)}
    (hoff : nb ≤ off) (hbl : D.bnd.length = nb) (hwl : D.wires.length = W)
    (hb : goBF P K bf D.bnd 0 = true) (hw : goWF P K wf D.wires 0 = true)
    (hn : goNF P (legF K off nb W wf bf df) D.nodes N.nodes 0 (nb + 2 * W) = true)
    (hl : labsF df nb off W L = true) (hi : N.int = (List.range W).map (off + ·))
    (hbd : N.bnd = List.range nb) : D.check L off = true ∧ D.toNet off = N := by
  obtain ⟨n1, n2, -, n4, n5⟩ := goNF_ok P _ _ _ _ _ hn
  obtain ⟨b, T, hT⟩ := table_exists df (off + W)
  have hTq : ∀ l, inQ nb off W l = true → ent b T l = df l := fun l h => hT l (by
    simp only [inQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega)
  have hends : (ends D).length = nb + 2 * W := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, hbl, hwl]
  refine bridgeD_ok P K b off (packW P K D.wires) T D N L
    (bridgeR_ok _ _ _ _ _ _ _ _ _ ?_ ?_ (by simp) ?_ ?_ ?_ ?_)
  · unfold bridgeH
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, hbl]
    refine ⟨⟨⟨⟨hoff, incrL_of_pairwise _ n2⟩, fun x hx => ?_⟩, hbd⟩, n1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := nodeF_ok (n4 i hi (by omega))
    exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  · refine List.all_eq_true.2 fun p hp => ?_
    have : portB P K p = true := by
      rcases List.mem_append.1 hp with hp | hp
      · exact (goBF_ok P K _ _ _ hb).1 p hp
      · obtain ⟨w, hw', hp⟩ := List.mem_flatMap.1 hp
        have := (goWF_ok P K _ _ _ hw).1 w hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact this.1
        · exact this.2
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using portB_ok this
  · rw [n5, hends]; simp
  · rw [hbl, hwl]
    simp only [labsF, labsOK, Bool.and_eq_true] at hl ⊢
    refine ⟨⟨hl.1.1, List.all_eq_true.2 fun q hq => ?_⟩, hl.2⟩
    have := List.all_eq_true.1 hl.1.2 q hq
    by_cases hq' : inQ nb off W q.1 = true
    · simpa [hq', hTq _ hq'] using this
    · simp [hq']
  · rw [hi, hwl]; simp
  · refine all_of_get _ _ _ fun i hi hj => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nodeF_ok (n4 i hi hj)
    obtain ⟨a1, a2⟩ := legsF_ok _ _ _ _ h6
    obtain ⟨b1, b2⟩ := legsF_ok _ _ _ _ h7
    have key : ∀ (o : Bool) (k : ℕ), pkey P ⟨D.nodes[i].id, o, 0⟩ + k = pkey P ⟨D.nodes[i].id, o, k⟩ :=
      fun o k => by simp [pkey]
    have leg : ∀ (o : Bool) (k l d : ℕ), k < P →
        legF K off nb W wf bf df l (pkey P ⟨D.nodes[i].id, o, 0⟩ + k) d = true →
        legOK P K off (packW P K D.wires) D ⟨D.nodes[i].id, o, k⟩ l = true ∧ d = ent b T l := by
      intro o k l d hk h
      rw [key] at h
      obtain ⟨c1, c2, c3⟩ := legOK_of_legF hb hbl hw hwl _ hk l d h
      exact ⟨c1, by rw [hT l (by omega)]; exact c2⟩
    unfold nodeOKD
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, a1⟩, b1⟩, ?_⟩, ?_⟩
    · refine all_of_get _ _ _ fun k hk hk' => ?_
      simp only [List.getElem_range, Bool.and_eq_true, beq_iff_eq]
      exact leg true k _ _ (by omega) (a2 k hk')
    · refine all_of_get _ _ _ fun k hk hk' => ?_
      simp only [List.getElem_range, Bool.and_eq_true, beq_iff_eq]
      exact leg false k _ _ (by omega) (b2 k hk')

end DBridge
end ArchytasZX
