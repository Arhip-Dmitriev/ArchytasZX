/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BridgeRuns
import ArchytasZX.KRec

/-!
# The diagram bridge by chunks

`bridgeL` proves `bridgeD` for a diagram of one dimension from facts on chunks of its nodes and
wires: `goW` reads a chunk of wires against one packed number, `goN` a chunk of nodes with every
leg looked up in the packed number of its wire's chunk. `WC.snoc` and `NC.cat` join chunks. The
label table is `labs0`.
-/

namespace ArchytasZX
namespace DBridge

open KRec

/-- Every label below `M` with dimension index `0`. -/
@[irreducible] def labs0 (M : ℕ) : List (ℕ × ℕ) := (List.range M).map fun l => (l, 0)

theorem labs0_fst (M : ℕ) : (labs0 M).map Prod.fst = List.range M := by
  simp [labs0, Function.comp_def]

theorem lookup_labs0 (M l : ℕ) : ((labs0 M).lookup l).getD 0 = 0 := by
  unfold labs0
  induction List.range M with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih

theorem incr_range' : ∀ (k a b : ℕ), a < b → incr a (List.range' b k) = true
  | 0, _, _, _ => rfl
  | k + 1, a, b, h => by
    rw [List.range'_succ, incr, incr_range' k b (b + 1) (Nat.lt_succ_self b)]
    simpa using h

theorem incrL_range (M : ℕ) : incrL (List.range M) = true := by
  rw [List.range_eq_range']
  cases M with
  | zero => rfl
  | succ k => rw [List.range'_succ]; exact incr_range' k 0 1 Nat.one_pos

theorem ent_zero (b l : ℕ) : ent b 0 l = 0 := by simp [ent]

theorem labsOK_labs0 (nb off W M : ℕ) (hnb : nb ≤ off) (hM : off + W ≤ M) :
    labsOK 1 0 nb off W (labs0 M) = true := by
  have hlen : ((List.range M).filter (inQ nb off W)).length = nb + W := by
    have hp : ((List.range M).filter (inQ nb off W)).Perm
        (List.range nb ++ (List.range W).map (off + ·)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).2 fun x => ?_
      · refine List.nodup_append.2 ⟨List.nodup_range, List.nodup_range.map fun _ _ h => by omega,
          fun x hx y hy e => ?_⟩
        simp only [List.mem_range, List.mem_map] at hx hy
        obtain ⟨j, -, rfl⟩ := hy
        omega
      · simp only [List.mem_filter, List.mem_range, inQ, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, List.mem_append, List.mem_map]
        constructor
        · rintro ⟨-, h | ⟨h1, h2⟩⟩
          · exact .inl h
          · exact .inr ⟨x - off, by omega, by omega⟩
        · rintro (h | ⟨j, hj, rfl⟩)
          · exact ⟨by omega, .inl h⟩
          · exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩
    simpa using hp.length_eq
  unfold labsOK
  rw [labs0_fst, incrL_range, hlen]
  simp [labs0, ent_zero]

/-! ## Wires -/

/-- A port's position and key in range. -/
def portB (P K : ℕ) (p : Port) : Bool := Nat.blt p.pos P && Nat.blt (pkey P p) (2 ^ K)

theorem portB_ok {P K : ℕ} {p : Port} (h : portB P K p = true) : p.pos < P ∧ pkey P p < 2 ^ K := by
  simpa only [portB, Bool.and_eq_true, Nat.blt_eq] using h

/-- The keys of the wires' ends, in range, are the fields of `s`. -/
noncomputable def goW (P K : ℕ) (ws : List (Port × Port)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih s => andK (portB P K w.1) (andK (portB P K w.2)
      (andK (Nat.beq (Nat.mod s (2 ^ (2 * K))) (Nat.add (pkey P w.1) (Nat.mul (2 ^ K) (pkey P w.2))))
        (ih (Nat.shiftRight s (2 * K)))))) ws

theorem goW_cons (P K : ℕ) (w : Port × Port) (ws : List (Port × Port)) (s : ℕ) :
    goW P K (w :: ws) s = (portB P K w.1 && (portB P K w.2 &&
      (Nat.beq (s % 2 ^ (2 * K)) (pkey P w.1 + 2 ^ K * pkey P w.2) &&
        goW P K ws (s >>> (2 * K))))) := by
  simp only [← andK_eq]; rfl

theorem goW_ok (P K : ℕ) : ∀ (ws : List (Port × Port)) (s : ℕ), goW P K ws s = true →
    (∀ w ∈ ws, portB P K w.1 = true ∧ portB P K w.2 = true) ∧
      ∀ j (hj : j < ws.length),
        (s >>> (2 * K * j)) % 2 ^ (2 * K) = pkey P ws[j].1 + 2 ^ K * pkey P ws[j].2
  | [], _, _ => ⟨by simp, fun j hj => absurd hj (by simp)⟩
  | w :: ws, s, h => by
    simp only [goW_cons, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨i1, i2⟩ := goW_ok P K ws _ h4
    refine ⟨fun w' hw' => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact ⟨h1, h2⟩
      · exact i1 w' hw'
    · cases j with
      | zero => simpa using h3
      | succ j =>
        have := i2 j (by simpa using hj)
        rw [← Nat.shiftRight_add] at this
        rw [show 2 * K * (j + 1) = 2 * K + 2 * K * j by ring]
        simpa using this

/-- The keys of the ports, in range, are the fields of `s`. -/
def goB (P K : ℕ) : List Port → ℕ → Bool
  | [], _ => true
  | p :: ps, s => portB P K p && Nat.beq (s % 2 ^ K) (pkey P p) && goB P K ps (s >>> K)

theorem goB_ok (P K : ℕ) : ∀ (ps : List Port) (s : ℕ), goB P K ps s = true →
    (∀ p ∈ ps, portB P K p = true) ∧
      ∀ j (hj : j < ps.length), (s >>> (K * j)) % 2 ^ K = pkey P ps[j]
  | [], _, _ => ⟨by simp, fun j hj => absurd hj (by simp)⟩
  | p :: ps, s, h => by
    simp only [goB, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨h1, h3⟩, h4⟩ := h
    obtain ⟨i1, i2⟩ := goB_ok P K ps _ h4
    refine ⟨fun w' hw' => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact h1
      · exact i1 w' hw'
    · cases j with
      | zero => simpa using h3
      | succ j =>
        have := i2 j (by simpa using hj)
        rw [← Nat.shiftRight_add] at this
        rw [show K * (j + 1) = K + K * j by ring]
        simpa using this

/-- The packed pair of wire `j` in chunks of `B` wires. -/
noncomputable def wat (K B : ℕ) (cs : List ℕ) (j : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (getK cs (Nat.div j B)) (Nat.mul (2 * K) (Nat.mod j B))) (2 ^ (2 * K))

theorem wat_eq (K B : ℕ) (cs : List ℕ) (j : ℕ) :
    wat K B cs j = (cs.getD (j / B) 0 >>> (2 * K * (j % B))) % 2 ^ (2 * K) := by
  rw [← getK_eq]; rfl

/-- `n` wires, their ends in range, packed in the chunks `cs` of `B` wires. -/
structure WC (P K B : ℕ) (cs : List ℕ) (n : ℕ) (ws : List (Port × Port)) : Prop where
  len : ws.length = n
  rng : ∀ w ∈ ws, portB P K w.1 = true ∧ portB P K w.2 = true
  key : ∀ j (hj : j < ws.length), wat K B cs j = pkey P ws[j].1 + 2 ^ K * pkey P ws[j].2

theorem WC.nil (P K B : ℕ) : WC P K B [] 0 [] :=
  ⟨rfl, by simp, fun j hj => absurd hj (by simp)⟩

theorem WC.snoc {P K B n : ℕ} {cs : List ℕ} {ws : List (Port × Port)} (h : WC P K B cs n ws)
    (s k m : ℕ) (u : List (Port × Port)) (hB : 0 < B) (hn : n = B * cs.length) (hm : n + k = m)
    (hk : k ≤ B) (hu : Nat.beq u.length k = true) (g : goW P K u s = true) :
    WC P K B (cs ++ [s]) m (ws ++ u) := by
  obtain ⟨g1, g2⟩ := goW_ok P K u s g
  have hu' : u.length = k := by simpa using hu
  have hl := h.len
  refine ⟨by simp [hl, hu', hm], fun w hw => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact h.rng w hw
    · exact g1 w hw
  · rw [List.length_append] at hj
    by_cases hjn : j < ws.length
    · have hc : j / B < cs.length := Nat.div_lt_of_lt_mul (by omega)
      have := h.key j hjn
      rw [wat_eq] at this ⊢
      rw [List.getD_append _ _ _ _ hc, this]
      simp only [List.getElem_append_left hjn]
    · obtain ⟨i, rfl⟩ : ∃ i, j = B * cs.length + i := ⟨j - B * cs.length, by omega⟩
      have hi : i < B := by omega
      have hiu : i < u.length := by omega
      rw [wat_eq]
      rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
        List.getD_cons_zero, g2 i hiu]
      have e : (ws ++ u)[B * cs.length + i]'(by simp; omega) = u[i] := by
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [e]

/-! ## Nodes -/

/-- The port of key `q` is at label `l`: boundary slot `l`, else wire `l - off`. -/
noncomputable def legL (K off nb W B BK : ℕ) (cs : List ℕ) (l q : ℕ) : Bool :=
  ifK (Nat.blt l off) (andK (Nat.blt l nb) (Nat.beq (Nat.mod (Nat.shiftRight BK (Nat.mul K l)) (2 ^ K)) q))
    (andK (Nat.blt (Nat.sub l off) W) (orK (Nat.beq (Nat.mod (wat K B cs (Nat.sub l off)) (2 ^ K)) q)
      (Nat.beq (Nat.div (wat K B cs (Nat.sub l off)) (2 ^ K)) q)))

theorem legL_eq (K off nb W B BK : ℕ) (cs : List ℕ) (l q : ℕ) : legL K off nb W B BK cs l q =
    bif Nat.blt l off then Nat.blt l nb && Nat.beq ((BK >>> (K * l)) % 2 ^ K) q
    else Nat.blt (l - off) W &&
      (Nat.beq (wat K B cs (l - off) % 2 ^ K) q || Nat.beq (wat K B cs (l - off) / 2 ^ K) q) := by
  simp only [← andK_eq, ← orK_eq, ← ifK_eq]; rfl

/-- The legs of keys `q, q + 1, …` at the labels, each of dimension index `0`. -/
noncomputable def legsL (f : ℕ → ℕ → Bool) (q : ℕ) (ds ls : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ ls => List.rec true (fun _ _ _ => false) ls)
    (fun d _ ih q ls => List.rec false
      (fun l ls _ => andK (Nat.beq d 0) (andK (f l q) (ih (Nat.succ q) ls))) ls) ds q ls

theorem legsL_cons (f : ℕ → ℕ → Bool) (q d : ℕ) (ds : List ℕ) (l : ℕ) (ls : List ℕ) :
    legsL f q (d :: ds) (l :: ls) = (Nat.beq d 0 && (f l q && legsL f (q + 1) ds ls)) := by
  simp only [← andK_eq]; rfl

theorem legsL_ok (f : ℕ → ℕ → Bool) : ∀ (q : ℕ) (ds ls : List ℕ), legsL f q ds ls = true →
    ls.length = ds.length ∧ ∀ k (hk : k < ls.length), ds.getD k 0 = 0 ∧ f ls[k] (q + k) = true
  | _, [], [], _ => ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | _, [], _ :: _, h => absurd h Bool.false_ne_true
  | _, _ :: _, [], h => absurd h Bool.false_ne_true
  | q, d :: ds, l :: ls, h => by
    simp only [legsL_cons, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := legsL_ok f (q + 1) ds ls h3
    refine ⟨by simp [i1], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨by simpa using h1, by simpa using h2⟩
    | succ k =>
      obtain ⟨j1, j2⟩ := i2 k (by simpa using hk)
      refine ⟨by simpa using j1, ?_⟩
      rw [show q + (k + 1) = q + 1 + k by omega]
      simpa using j2

/-- The node `m` is `n` with its legs at the labels of `m`. -/
noncomputable def nodeL (P : ℕ) (f : ℕ → ℕ → Bool) (n : DNode) (m : Node) : Bool :=
  andK (kindK m.kind n.kind) (andK (Nat.beq m.dim n.dim) (andK (Nat.beq m.ph n.ph)
    (andK (Nat.ble (lenK n.outs) P) (andK (Nat.ble (lenK n.ins) P)
      (andK (legsL f (pkey P ⟨n.id, true, 0⟩) n.outs m.outs)
        (legsL f (pkey P ⟨n.id, false, 0⟩) n.ins m.ins))))))

theorem nodeL_ok {P : ℕ} {f : ℕ → ℕ → Bool} {n : DNode} {m : Node} (h : nodeL P f n m = true) :
    m.kind = n.kind ∧ m.dim = n.dim ∧ m.ph = n.ph ∧ n.outs.length ≤ P ∧ n.ins.length ≤ P ∧
      legsL f (pkey P ⟨n.id, true, 0⟩) n.outs m.outs = true ∧
        legsL f (pkey P ⟨n.id, false, 0⟩) n.ins m.ins = true := by
  simp only [nodeL, andK_eq, lenK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨kindK_ok _ _ h.1, h.2⟩

/-- The nodes from index `i` are those of `nd`, their ids increase from `lo` and stay below `hi`,
and they have `s` legs. -/
noncomputable def goN (P : ℕ) (f : ℕ → ℕ → Bool) (nd : ℕ → Node) (hi : ℕ) (ns : List DNode) :
    ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ lo s => andK (Nat.ble lo hi) (Nat.beq s 0))
    (fun n _ ih i lo s => andK (Nat.ble lo n.id) (andK (nodeL P f n (nd i))
      (andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) s)
        (ih (Nat.succ i) (Nat.succ n.id) (Nat.sub s (Nat.add (lenK n.outs) (lenK n.ins))))))) ns

theorem goN_nil (P : ℕ) (f : ℕ → ℕ → Bool) (nd : ℕ → Node) (hi i lo s : ℕ) :
    goN P f nd hi [] i lo s = (Nat.ble lo hi && Nat.beq s 0) := andK_eq _ _

theorem goN_cons (P : ℕ) (f : ℕ → ℕ → Bool) (nd : ℕ → Node) (hi : ℕ) (n : DNode) (ns : List DNode)
    (i lo s : ℕ) : goN P f nd hi (n :: ns) i lo s = (Nat.ble lo n.id && (nodeL P f n (nd i) &&
      (Nat.ble (n.outs.length + n.ins.length) s &&
        goN P f nd hi ns (i + 1) (n.id + 1) (s - (n.outs.length + n.ins.length))))) := by
  simp only [← andK_eq, ← lenK_eq]; rfl

/-- Nodes `a` up to `b` are those of `nd`, their ids increase in `[lo, hi)`, with `s` legs. -/
structure NC (P : ℕ) (f : ℕ → ℕ → Bool) (nd : ℕ → Node) (a b lo hi s : ℕ) (xs : List DNode) :
    Prop where
  len : a + xs.length = b
  inc : (xs.map (·.id)).Pairwise (· < ·)
  rng : ∀ x ∈ xs, lo ≤ x.id ∧ x.id < hi
  le : lo ≤ hi
  node : ∀ i (hi : i < xs.length), nodeL P f xs[i] (nd (a + i)) = true
  sum : (xs.map fun n => n.outs.length + n.ins.length).sum = s

theorem goN_ok (P : ℕ) (f : ℕ → ℕ → Bool) (nd : ℕ → Node) (hi : ℕ) :
    ∀ (xs : List DNode) (a lo s : ℕ), goN P f nd hi xs a lo s = true →
      NC P f nd a (a + xs.length) lo hi s xs
  | [], a, lo, s, h => by
    simp only [goN_nil, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨rfl, by simp, by simp, h.1, fun i hi => absurd hi (by simp), by simp [h.2]⟩
  | n :: xs, a, lo, s, h => by
    simp only [goN_cons, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ih := goN_ok P f nd hi xs _ _ _ h4
    refine ⟨rfl, ?_, fun x hx => ?_, by have := ih.le; omega, fun i hi' => ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih.inc⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      have := (ih.rng x hx).1
      omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · have := ih.le; omega
      · have := ih.rng x hx; omega
    · cases i with
      | zero => simpa using h2
      | succ i =>
        have := ih.node i (by simpa using hi')
        rw [show a + (i + 1) = a + 1 + i by omega]
        simpa using this
    · rw [List.map_cons, List.sum_cons, ih.sum]
      omega

theorem NC.mk' {P : ℕ} {f : ℕ → ℕ → Bool} {nd : ℕ → Node} {a k b lo hi s : ℕ} {xs : List DNode}
    (hb : a + k = b) (hk : Nat.beq xs.length k = true) (h : goN P f nd hi xs a lo s = true) :
    NC P f nd a b lo hi s xs := by
  have hk' : xs.length = k := by simpa using hk
  subst hb hk'
  exact goN_ok P f nd hi xs a lo s h

theorem NC.cat {P : ℕ} {f : ℕ → ℕ → Bool} {nd : ℕ → Node} {a b c lo m hi s t r : ℕ}
    {xs ys : List DNode} (h : NC P f nd a b lo m s xs) (g : NC P f nd b c m hi t ys)
    (hr : s + t = r) : NC P f nd a c lo hi r (xs ++ ys) := by
  have hl := h.len
  refine ⟨by rw [List.length_append, ← Nat.add_assoc, hl, g.len], ?_, fun x hx => ?_,
    h.le.trans g.le, fun i hi' => ?_, by rw [List.map_append, List.sum_append, h.sum, g.sum, hr]⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h.inc, g.inc, fun x hx y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    exact (h.rng u hu).2.trans_le (g.rng v hv).1
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h.rng x hx).1, (h.rng x hx).2.trans_le g.le⟩
    · exact ⟨h.le.trans (g.rng x hx).1, (g.rng x hx).2⟩
  · by_cases hx : i < xs.length
    · rw [List.getElem_append_left hx]
      exact h.node i hx
    · rw [List.getElem_append_right (by omega)]
      have := g.node (i - xs.length) (by rw [List.length_append] at hi'; omega)
      rwa [show b + (i - xs.length) = a + i by omega] at this

/-! ## The bridge -/

theorem incrL_of_pairwise : ∀ (l : List ℕ), l.Pairwise (· < ·) → incrL l = true
  | [], _ => rfl
  | a :: l, h => go a l h
where
  go : ∀ (a : ℕ) (l : List ℕ), (a :: l).Pairwise (· < ·) → incr a l = true
    | _, [], _ => rfl
    | a, b :: l, h => by
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      rw [incr, go b l h2]
      simpa using h1 b List.mem_cons_self

theorem all_of_get {α β : Type} (f : α × β → Bool) (xs : List α) (ys : List β)
    (h : ∀ i (hi : i < xs.length) (hj : i < ys.length), f (xs[i], ys[i]) = true) :
    (xs.zip ys).all f = true := by
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [List.length_zip] at hi
  rw [List.getElem_zip]
  exact h i (by omega) (by omega)

/-- A leg found by `legL` passes `legOK` against the packed wires. -/
theorem legOK_of_legL {P K off nb W B BK : ℕ} {cs : List ℕ} {D : Diagram}
    (hb : goB P K D.bnd BK = true) (hbl : D.bnd.length = nb) (hw : WC P K B cs W D.wires)
    (p : Port) (hp : p.pos < P) (l : ℕ) (h : legL K off nb W B BK cs l (pkey P p) = true) :
    legOK P K off (packW P K D.wires) D p l = true := by
  rw [legL_eq] at h
  unfold legOK
  by_cases hl : l < off
  · rw [ite_eq_left hl]
    rw [show Nat.blt l off = true by simpa using hl, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨b1, b2⟩ := goB_ok P K _ _ hb
    have hj : l < D.bnd.length := by omega
    rw [b2 l hj] at h2
    have := pkey_inj P _ _ (portB_ok (b1 _ (List.getElem_mem hj))).1 hp h2
    simp [List.getElem?_eq_getElem hj, this]
  · rw [ite_eq_right hl]
    rw [show Nat.blt l off = false from Bool.eq_false_iff.2 (by simpa using hl), Bool.cond_false] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : l - off < D.wires.length := by rw [hw.len]; exact h1
    have hk : ∀ w ∈ D.wires, pkey P w.1 < 2 ^ K ∧ pkey P w.2 < 2 ^ K := fun w hw' =>
      ⟨(portB_ok (hw.rng w hw').1).2, (portB_ok (hw.rng w hw').2).2⟩
    have e : (packW P K D.wires >>> (2 * K * (l - off))) % 2 ^ (2 * K) = wat K B cs (l - off) := by
      rw [Nat.shiftRight_eq_div_pow, packW_get P K _ _ hj hk, hw.key _ hj]
    simp only [wireHas, e, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨hj, h2⟩

theorem nodeOKD_of_nodeL {P K off nb W B BK : ℕ} {cs : List ℕ} {D : Diagram}
    (hb : goB P K D.bnd BK = true) (hbl : D.bnd.length = nb) (hw : WC P K B cs W D.wires)
    (n : DNode) (m : Node) (h : nodeL P (legL K off nb W B BK cs) n m = true) :
    nodeOKD P K 1 off (packW P K D.wires) 0 D n m = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nodeL_ok h
  obtain ⟨a1, a2⟩ := legsL_ok _ _ _ _ h6
  obtain ⟨b1, b2⟩ := legsL_ok _ _ _ _ h7
  have key : ∀ (o : Bool) (k : ℕ), pkey P ⟨n.id, o, 0⟩ + k = pkey P ⟨n.id, o, k⟩ := fun o k => by
    simp [pkey]
  unfold nodeOKD
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, a1⟩, b1⟩, ?_⟩, ?_⟩
  · refine all_of_get _ _ _ fun i hi hj => ?_
    obtain ⟨c1, c2⟩ := a2 i hj
    rw [key] at c2
    simp only [List.getElem_range, Bool.and_eq_true, beq_iff_eq, ent_zero]
    exact ⟨legOK_of_legL hb hbl hw _ (by simp only; omega) _ c2, c1⟩
  · refine all_of_get _ _ _ fun i hi hj => ?_
    obtain ⟨c1, c2⟩ := b2 i hj
    rw [key] at c2
    simp only [List.getElem_range, Bool.and_eq_true, beq_iff_eq, ent_zero]
    exact ⟨legOK_of_legL hb hbl hw _ (by simp only; omega) _ c2, c1⟩

/-- `bridgeD` from the boundary, the wires and the nodes by chunks. -/
theorem bridgeL {P K off nb W B BK m hi M : ℕ} {cs : List ℕ} {nd : ℕ → Node} {D : Diagram}
    (hb : goB P K D.bnd BK = true) (hbl : D.bnd.length = nb) (hoff : nb ≤ off) (hM : off + W ≤ M)
    (hw : WC P K B cs W D.wires)
    (hn : NC P (legL K off nb W B BK cs) nd 0 m 0 hi (nb + 2 * W) D.nodes) :
    bridgeD P K 1 off (packW P K D.wires) 0 D
      ⟨(List.range' 0 m).map nd, (List.range W).map (off + ·), List.range nb⟩ (labs0 M) = true := by
  have hm : D.nodes.length = m := by have := hn.len; omega
  have hends : (ends D).length = nb + 2 * W := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, hbl, hw.len]
  refine bridgeR_ok _ _ _ _ _ _ _ _ _ ?_ ?_ (by simp) ?_ ?_ ?_ ?_
  · unfold bridgeH
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, hbl]
    refine ⟨⟨⟨⟨hoff, incrL_of_pairwise _ hn.inc⟩, fun x hx => ?_⟩, trivial⟩, by simp [hm]⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := hn.node i hi
    exact ⟨(nodeL_ok this).2.2.2.1, (nodeL_ok this).2.2.2.2.1⟩
  · refine List.all_eq_true.2 fun p hp => ?_
    have : portB P K p = true := by
      rcases List.mem_append.1 hp with hp | hp
      · exact (goB_ok P K _ _ hb).1 p hp
      · obtain ⟨w, hw', hp⟩ := List.mem_flatMap.1 hp
        have := hw.rng w hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact this.1
        · exact this.2
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using portB_ok this
  · rw [hn.sum, hends]; simp
  · rw [hbl, hw.len]; exact labsOK_labs0 nb off W M hoff hM
  · simp [hw.len]
  · refine all_of_get _ _ _ fun i hi hj => ?_
    have := hn.node i hi
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at this ⊢
    exact nodeOKD_of_nodeL hb hbl hw _ _ this

end DBridge
end ArchytasZX
