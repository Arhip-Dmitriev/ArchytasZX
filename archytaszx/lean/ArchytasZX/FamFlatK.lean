/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamFlat

/-!
# The expansion of a flat diagram in key order

`expandK_flat`: for `FlatD B` the expansion in key order at `n` copies is `St I S n B []`, `S` the
boxed nodes and `I` ids with `IdOK`, one box copied at a time (`expand_St`), each slot leg's copy `t`
followed through the stages (`StepOK.stepIx`).
-/

namespace ArchytasZX

namespace Diagram

open List

variable {B : Diagram} {I : ℕ → ℕ → ℕ} {S : ℕ → Bool} {n : ℕ}

/-- What a stage of the expansion satisfies before the boxes `rest`. -/
structure StageOK (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (n : ℕ) (B : Diagram) (rest : List DBox) :
    Prop where
  idok : IdOK I S n B
  sub : ∀ x, S x → x ∈ B.nodes.map (·.id)
  wS : ∀ w ∈ B.wires, S w.1.node = S w.2.node
  csub : ∀ c ∈ rest, ∀ x ∈ c.nodes, x ∈ B.nodes.map (·.id)
  cS : ∀ c ∈ rest, ∀ x ∈ c.nodes, S x = false
  wc : ∀ c ∈ rest, ∀ w ∈ B.wires, (w.1.node ∈ c.nodes ↔ w.2.node ∈ c.nodes)
  o1 : ∀ c ∈ rest, (B.outs.filter (inS c)).length ≤ 1
  i1 : ∀ c ∈ rest, (B.ins.filter (inS c)).length ≤ 1
  incr : rest.Pairwise fun b c => b.id < c.id
  disj : rest.Pairwise fun b c => ∀ x ∈ b.nodes, x ∉ c.nodes
  par : ∀ c ∈ rest, c.parent = none
  ne : ∀ c ∈ rest, c.nodes ≠ []
  ports : ∀ c ∈ rest, c.ports = []

theorem StageOK.step {c : DBox} {rest : List DBox} (h : StageOK I S n B (c :: rest)) :
    StepOK I S n B c rest where
  idok := h.idok
  sub := h.sub
  csub := h.csub c List.mem_cons_self
  cS := h.cS c List.mem_cons_self
  wS := h.wS
  wc := h.wc c List.mem_cons_self
  o1 := h.o1 c List.mem_cons_self
  i1 := h.i1 c List.mem_cons_self
  rid := fun d hd => ((List.pairwise_cons.1 h.incr).1 d hd).ne'
  rdis := fun d hd x hx hc => (List.pairwise_cons.1 h.disj).1 d hd x hc hx
  rne := fun d hd => h.ne d (List.mem_cons_of_mem _ hd)
  rpt := fun d hd => h.ports d (List.mem_cons_of_mem _ hd)

theorem StageOK.next {c : DBox} {rest : List DBox} (h : StageOK I S n B (c :: rest)) :
    StageOK (nextI I (St I S n B (c :: rest)) c) (nextS S c) n B rest where
  idok := h.step.next
  sub := fun x hx => by
    simp only [nextS, Bool.or_eq_true, decide_eq_true_eq] at hx
    exact hx.elim (h.sub x) (h.csub c List.mem_cons_self x)
  wS := fun w hw => by
    unfold nextS
    rw [h.wS w hw, decide_eq_decide.2 (h.wc c List.mem_cons_self w hw)]
  csub := fun d hd => h.csub d (List.mem_cons_of_mem _ hd)
  cS := fun d hd x hx => by
    simp only [nextS, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨h.cS d (List.mem_cons_of_mem _ hd) x hx, h.step.rdis d hd x hx⟩
  wc := fun d hd => h.wc d (List.mem_cons_of_mem _ hd)
  o1 := fun d hd => h.o1 d (List.mem_cons_of_mem _ hd)
  i1 := fun d hd => h.i1 d (List.mem_cons_of_mem _ hd)
  incr := (List.pairwise_cons.1 h.incr).2
  disj := (List.pairwise_cons.1 h.disj).2
  par := fun d hd => h.par d (List.mem_cons_of_mem _ hd)
  ne := fun d hd => h.ne d (List.mem_cons_of_mem _ hd)
  ports := fun d hd => h.ports d (List.mem_cons_of_mem _ hd)

/-- Where the slot leg `p`'s copy `t` is at a stage. -/
def now (I : ℕ → ℕ → ℕ) (S : ℕ → Bool) (p : Port) (t : ℕ) : Port :=
  if S p.node then cpP I p t else p

/-- The copy index still to read at a stage. -/
def togo (S : ℕ → Bool) (p : Port) (t : ℕ) : List ℕ := if S p.node then [] else [t]

theorem bnd_St (rest : List DBox) : (St I S n B rest).bnd = B.bnd.flatMap (im I S n) := by
  simp [bnd, St]

theorem now_mem {rest : List DBox} {p : Port} (hp : p ∈ B.bnd) {t : ℕ} (ht : t < n) :
    now I S p t ∈ (St I S n B rest).bnd := by
  rw [bnd_St]
  refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
  unfold now im
  split_ifs
  · exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
  · simp

theorem getD_idxOf {l : List Port} {q : Port} (h : q ∈ l) : l.getD (l.idxOf q) Port.dflt = q := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

theorem StepOK.stepIx {c : DBox} {rest : List DBox} (h : StepOK I S n B c rest)
    (hpar : c.parent = none) (hpt : c.ports = []) {p : Port} (hp : p ∈ B.bnd) {t : ℕ} (ht : t < n)
    (s : ℕ) (hs : (St I S n B (c :: rest)).bnd.getD s Port.dflt = now I S p t) :
    let r := (St I S n B (c :: rest)).stepIx (fun _ => n) c (s, togo S p t)
    (St (nextI I (St I S n B (c :: rest)) c) (nextS S c) n B rest).bnd.getD r.1 Port.dflt =
        now (nextI I (St I S n B (c :: rest)) c) (nextS S c) p t ∧ r.2 = togo (nextS S c) p t := by
  have hc : (St I S n B (c :: rest)).crossP c = fun _ => false := funext (h.crossP _)
  have hcopy := h.copy
  set D := St I S n B (c :: rest) with hD
  have hq := now_mem (I := I) (S := S) (rest := c :: rest) hp ht
  have hφ : φS (D.nimg c n) (D.gN c) (now I S p t) (togo S p t) =
      (now (nextI I D c) (nextS S c) p t, togo (nextS S c) p t) := by
    have hoff : ∀ q, inS c q = false → D.nimg c n q = [q] := fun q hq => by
      simp [nimg, hq, hc, growImg, shiftPos]
    unfold φS gN now togo nextS
    by_cases hS : S p.node
    · have h1 : p.node ∉ c.nodes := fun hm => by rw [h.cS _ hm] at hS; exact absurd hS (by simp)
      have h2 : inS c (cpP I p t) = false := h.copy_inS hS ht
      simp only [hS, ite_true, h2, hc, Bool.or_false, Bool.false_eq_true, ite_false, hoff _ h2,
        List.headD_cons, Bool.true_or]
      simp [cpP, nextI, h1]
    · by_cases hx : p.node ∈ c.nodes
      · have h2 : inS c p = true := by simpa [inS] using hx
        simp only [hS, Bool.false_eq_true, ite_false, h2, Bool.true_or, ite_true, hx, decide_true,
          Bool.or_true, List.getLastD_cons, List.getLastD_nil, List.dropLast_singleton, nimg]
        rw [List.getD_eq_getElem _ _ (by simpa using ht)]
        simp [cpP, nextI, hx]
      · have h2 : inS c p = false := by simpa [inS] using hx
        simp only [hS, Bool.false_eq_true, ite_false, h2, hc, Bool.or_false, hoff _ h2,
          List.headD_cons, hx, decide_false]
  have hstep : D.stepIx (fun _ => n) c (s, togo S p t) =
      ((St (nextI I D c) (nextS S c) n B rest).bnd.idxOf (now (nextI I D c) (nextS S c) p t),
        togo (nextS S c) p t) := by
    unfold Diagram.stepIx
    simp only [gather_none D c hpar, ite_self, hpt, ite_true, ixMap, hs]
    rw [getD_idxOf hq, hφ, hcopy]
  simp only [hstep]
  exact ⟨getD_idxOf (now_mem hp ht), trivial⟩

theorem expand_St : ∀ (rest : List DBox) (I : ℕ → ℕ → ℕ) (S : ℕ → Bool),
    StageOK I S n B rest → ∃ I' : ℕ → ℕ → ℕ, IdOK I' (fun x => S x || inBoxes rest x) n B ∧
      ∀ f, rest.length ≤ f →
        expandFuel (fun _ => n) f (St I S n B rest) =
          St I' (fun x => S x || inBoxes rest x) n B [] ∧
        ∀ p ∈ B.bnd, ∀ t < n, ∀ s, (St I S n B rest).bnd.getD s Port.dflt = now I S p t →
          (St I' (fun x => S x || inBoxes rest x) n B []).bnd.getD
            (bidxFuel (fun _ => n) f (St I S n B rest) (s, togo S p t)).1 Port.dflt =
              now I' (fun x => S x || inBoxes rest x) p t
  | [], I, S, h => by
    have hS : (fun x => S x || inBoxes [] x) = S := funext fun x => by simp [inBoxes]
    rw [hS]
    refine ⟨I, h.idok, fun f _ => ⟨expandFuel_nil _ _ rfl f, fun p _ t _ s hs => ?_⟩⟩
    have : bidxFuel (fun _ => n) f (St I S n B []) (s, togo S p t) = (s, togo S p t) := by
      cases f with
      | zero => rfl
      | succ f => simp [bidxFuel, pick, St]
    rw [this]; exact hs
  | c :: rest, I, S, h => by
    obtain ⟨I', hI, hf⟩ := expand_St rest _ _ h.next
    have hS : (fun x => nextS S c x || inBoxes rest x) = fun x => S x || inBoxes (c :: rest) x :=
      funext fun x => by simp [nextS, inBoxes, Bool.or_assoc]
    rw [hS] at hI hf
    refine ⟨I', hI, fun f hlen => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hlen; omega⟩
    have hp : (St I S n B (c :: rest)).pick = some c :=
      pick_head rfl h.par fun d hd => (List.pairwise_cons.1 h.incr).1 d hd
    have hpar := h.par c List.mem_cons_self
    have hpt := h.ports c List.mem_cons_self
    have hst : (St I S n B (c :: rest)).step (fun _ => n) c =
        St (nextI I (St I S n B (c :: rest)) c) (nextS S c) n B rest := by
      unfold Diagram.step
      rw [if_pos hpt, expandNode_none _ c hpar, h.step.copy]
    obtain ⟨h1, h2⟩ := hf g (by simpa using hlen)
    refine ⟨?_, fun p hpb t ht s hs => ?_⟩
    · rw [expandFuel_succ, hp]; simp only; rw [hst]; exact h1
    · obtain ⟨e1, e2⟩ := h.step.stepIx hpar hpt hpb ht s hs
      simp only [bidxFuel, hp, hst]
      rw [show (St I S n B (c :: rest)).stepIx (fun _ => n) c (s, togo S p t) =
        (((St I S n B (c :: rest)).stepIx (fun _ => n) c (s, togo S p t)).1, togo (nextS S c) p t)
          from Prod.ext rfl e2]
      exact h2 p hpb t ht _ e1

theorem St_none (I : ℕ → ℕ → ℕ) (n : ℕ) (B : Diagram) :
    St I (fun _ => false) n B B.boxes = B := by
  have h1 : ∀ {α : Type} (l : List α), l.flatMap (fun x => [x]) = l := fun l => by simp
  have h2 : im I (fun _ => false) n = fun p => [p] := funext fun p => by simp [im]
  simp only [St, Bool.false_eq_true, ite_false, h2, h1]

theorem FlatD.stage (h : FlatD B) (I : ℕ → ℕ → ℕ) (n : ℕ) :
    StageOK I (fun _ => false) n B B.boxes where
  idok := ⟨fun x y j k hx => absurd hx (by simp), fun x j hx => absurd hx (by simp)⟩
  sub := fun x hx => absurd hx (by simp)
  wS := fun _ _ => rfl
  csub := h.sub
  cS := fun _ _ _ _ => rfl
  wc := fun c hc w hw => h.wire w hw c hc
  o1 := h.outs1
  i1 := h.ins1
  incr := h.incr
  disj := h.disj
  par := h.par
  ne := h.ne
  ports := h.ports

theorem cidx_one (n : ℕ) : cidx (fun _ => n) [0] = (range n).map fun t => [t] := by
  simp only [cidx, List.map_cons, List.map_nil]
  exact List.map_eq_flatMap.symm

theorem FlatD.SL_eq (h : FlatD B) (n : ℕ) : B.SL (fun _ => n) =
    (range B.bnd.length).flatMap fun i => (range n).map fun t => (i, [t]) := by
  have hdom : B.SDom (fun _ => n) =
      (range B.bnd.length).flatMap fun i => (range n).map fun t => (i, [t]) := by
    unfold SDom
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [List.getD_eq_getElem _ _ hi, h.chain _ (List.getElem_mem hi), cidx_one, List.map_map]
    rfl
  have hkey : ∀ i < B.bnd.length, ∀ t, keyOf (B.keySig.getD i ([], [])) i [t] = [i, t] :=
    fun i hi t => by rw [h.key i hi]; rfl
  unfold SL
  rw [hdom]
  refine List.Pairwise.insertionSort_eq ?_
  rw [List.pairwise_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := n)).imp_of_mem fun {a b} _ _ hab => ?_
    rw [hkey i (List.mem_range.1 hi) a, hkey i (List.mem_range.1 hi) b]
    simp [lexLe, hab]
  · refine (List.pairwise_lt_range (n := B.bnd.length)).imp_of_mem fun {i i'} hi hi' hii => ?_
    intro x hx y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    rw [hkey i (List.mem_range.1 hi) a, hkey i' (List.mem_range.1 hi') b]
    simp [lexLe, hii]

/-- The expansion in key order of a flat diagram. -/
theorem expandK_flat (h : FlatD B) (n : ℕ) : ∃ I : ℕ → ℕ → ℕ, IdOK I (inBoxes B.boxes) n B ∧
    B.expandK (fun _ => n) = St I (inBoxes B.boxes) n B [] := by
  obtain ⟨I, hI, hf⟩ := expand_St B.boxes (fun _ _ => 0) (fun _ => false) (h.stage _ n)
  have hS : (fun x => false || inBoxes B.boxes x) = inBoxes B.boxes := funext fun x => by simp
  rw [hS] at hI hf
  rw [St_none] at hf
  obtain ⟨h1, h2⟩ := hf (B.boxes.length + 1) (by omega)
  refine ⟨I, hI, ?_⟩
  have hE : B.expand (fun _ => n) = St I (inBoxes B.boxes) n B [] := h1
  unfold expandK
  rw [hE, h.SL_eq]
  set E := St I (inBoxes B.boxes) n B [] with hEd
  have hL : ((range B.bnd.length).flatMap fun i => (range n).map fun t => (i, [t])).map
      (fun x => E.bnd.getD (B.bidx (fun _ => n) x).1 Port.dflt) = E.bnd := by
    rw [hEd, bnd_St, List.map_flatMap]
    conv_rhs => rw [← range_getD B.bnd, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hm : B.bnd.getD i Port.dflt ∈ B.bnd := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hb := h.bnd_in _ hm
    unfold im
    rw [if_pos hb, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have := h2 _ hm t (List.mem_range.1 ht) i (by simp [now])
    simp only [togo, Bool.false_eq_true, ite_false, now, hb, ite_true] at this
    rw [bnd_St] at this
    exact this
  dsimp only
  rw [hL]
  simp [bnd, hEd, St]

end Diagram

end ArchytasZX
