/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumTab

/-! # The node facts of a digit network by one check over the node list -/

namespace ArchytasZX.PSem

open ArchytasZX

/-- The one digit of label `l`: entry `l` below `nb`, else entry `l - off + nb`, of the table
`T` of `w`-bit numbers. -/
def digP (w nb off T l : ℕ) : List ℕ :=
  [(T >>> (w * bif l.blt nb then l else l - off + nb)) % 2 ^ w]

/-- The path and the other variables of a fragment, folded. -/
noncomputable def foldF (f : Frag) : Frag :=
  ⟨f.path.map fold, [((pvars f.phase ++ fvars f.cons).map fold, 0)], [], 1⟩

theorem disj_foldF {a b : Frag} (h : Disj (foldF a) (foldF b)) : Disj a b := by
  intro y hy
  obtain ⟨h1, h2, -⟩ := h (fold y) (List.mem_map.2 ⟨y, hy, rfl⟩)
  have h3 : y ∉ pvars b.phase ++ fvars b.cons := fun hm => h2 (by
    simp only [foldF, pvars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.mem_map.2 ⟨y, hm, rfl⟩)
  exact ⟨fun hm => h1 (List.mem_map.2 ⟨y, hm, rfl⟩), fun hm => h3 (List.mem_append_left _ hm),
    fun hm => h3 (List.mem_append_right _ hm)⟩

/-- `disjB_pairwise` with the masks over folded variables. -/
theorem disjF_pairwise (fs : List Frag) (h : disjB (fs.map foldF) 0 0 = true) :
    fs.Pairwise fun a b => Disj a b ∧ Disj b a :=
  (List.pairwise_map.1 (disjB_pairwise _ h)).imp fun h => ⟨disj_foldF h.1, disj_foldF h.2⟩

/-- A Z, X or F node on `2^k`, the labels or fresh digits `ys` and the phase terms `P` of its
fragment; or a B or S node on `2^k` and `2^ph`, `ys` its whole leg and its two parts. -/
structure NS where
  kind : Kind
  outs : List ℕ
  ins : List ℕ
  k : ℕ
  ph : ℕ
  ys : List ℕ
  P : Poly
  deriving DecidableEq

namespace NS

def node (s : NS) : Node := ⟨s.kind, s.outs, s.ins, s.k, s.ph⟩

/-- The phase vector a Z or X node reads, 0 for the other kinds. -/
def phi (s : NS) : ℕ :=
  match s.kind with
  | .Z | .X => s.ph
  | _ => 0

noncomputable def frag (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : Frag :=
  match s.kind with
  | .Z => zFragD dig s.ys (s.outs ++ s.ins) s.P
  | .X => xFragD M (2 ^ s.k) s.k dig s.P s.ys s.outs s.ins
  | .B | .S => bFrag dig (s.ys.getD 0 0) (s.ys.getD 1 0) (s.ys.getD 2 0)
  | _ => fFragD M (2 ^ s.k) s.k dig (s.outs.headD 0) (s.ins.headD 0)

/-- The exponent of `(rt 2)⁻¹` in the fragment's constant. -/
def ex (s : NS) : ℕ :=
  match s.kind with
  | .Z => 0
  | .X => s.k * (s.outs.length + s.ins.length)
  | .B | .S => 0
  | _ => s.k

noncomputable def pair (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : Node × Frag := (s.node, s.frag M dig)

/-- Every leg has `k` digits and `2^k` divides `M`. -/
def legsOK (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : Bool :=
  lensOK dig s.k (s.outs ++ s.ins) && decide (M = 2 ^ s.k * (M / 2 ^ s.k))

/-- `ls` the whole leg of a B or S node and `ps` its parts, of `ph + k`, `k` and `ph` digits. -/
def partsOK (dig : ℕ → List ℕ) (s : NS) (ls ps : List ℕ) : Bool :=
  decide (ls = [s.ys.getD 0 0]) && decide (ps = [s.ys.getD 1 0, s.ys.getD 2 0]) &&
    decide ((dig (s.ys.getD 0 0)).length = s.ph + s.k) &&
    decide ((dig (s.ys.getD 1 0)).length = s.k) && decide ((dig (s.ys.getD 2 0)).length = s.ph)

/-- The side conditions of one node, `lm` and `om` the bit masks of the labels and the folded
digits. -/
def ok (M : ℕ) (dig : ℕ → List ℕ) (pt : ℕ → List ℕ) (lm om : ℕ) (s : NS) : Bool :=
  (s.outs ++ s.ins).all (fun l => lm.testBit l) &&
    match s.kind with
    | .Z => lensOK dig s.k (s.outs ++ s.ins) && decide (s.ys.length = s.k) &&
        s.ys.all (fun a => decide (a ∈ s.outs ++ s.ins)) &&
        decide ((s.outs ++ s.ins).headD 0 ∈ s.outs ++ s.ins) &&
        tabEq M (polyTab (anchorD dig s.ys) s.P) (pt s.ph) && decide (anchorD dig s.ys).Nodup &&
        s.P.all (fun t => t.1.all fun x => decide (x ∈ anchorD dig s.ys))
    | .X => s.legsOK M dig && decide (s.ys.length = s.k) && decide s.ys.Nodup &&
        s.ys.all (fun y => !om.testBit (fold y)) && tabEq M (polyTab s.ys s.P) (pt s.ph) &&
        s.P.all (fun t => t.1.all fun x => decide (x ∈ s.ys))
    | .F => s.legsOK M dig && decide (s.outs = [s.outs.headD 0]) &&
        decide (s.ins = [s.ins.headD 0])
    | .B => s.partsOK dig s.outs s.ins
    | .S => s.partsOK dig s.ins s.outs
    | _ => false

/-- `ok` at every node. -/
def allOK (M : ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ) (pt : ℕ → List ℕ)
    (ss : List NS) : Bool :=
  ss.all (ok M dig pt (maskOf labs 0) (maskOf ((own.map Prod.fst).map fold) 0))

end NS

theorem lookup_none {y : ℕ} : ∀ {own : Own}, y ∉ own.map Prod.fst → List.lookup y own = none
  | [], _ => rfl
  | (a, b) :: own, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have h1 : (y == a) = false := by simpa using h.1
    simp only [List.lookup, h1]
    exact lookup_none h.2

theorem table_ok {M : ℕ} {ds : List ℕ} {P : Poly} {ts : List ℕ}
    (h : tabEq M (polyTab ds P) ts = true) (hnd : ds.Nodup)
    (hP : P.all (fun t => t.1.all fun x => decide (x ∈ ds)) = true) : tableOK M ds P ts = true :=
  tableOK_of_tab M ds P ts hnd (List.all_eq_true.2 fun t ht => List.all_eq_true.2 fun x hx =>
    (hasN_iff x ds).2 (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hP t ht) x hx))) h

theorem NS.sound (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (M : ℕ) (hM : 0 < M) (pt : ℕ → List ℕ) (hd : ∀ k, E.dimv k = 2 ^ k)
    (s : NS) (hph : ∀ v, E.phase s.phi v = (((pt s.phi).getD v 0 : ℕ) : ℝ) / M)
    (h : s.ok M dig pt (maskOf labs 0) (maskOf ((own.map Prod.fst).map fold) 0) = true) :
    ArchytasZX.val E σ s.node = fval M (s.frag M dig) (dbits own σ) := by
  obtain ⟨kind, outs, ins, k, ph, ys, P⟩ := s
  simp only [NS.ok, Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hlabs : ∀ l ∈ outs ++ ins, l ∈ labs := fun l hx => by
    simpa [testBit_maskOf] using List.all_eq_true.1 hl l hx
  cases kind
  case Z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlen, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact z_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) hlabs hlen ys h1
      (fun a ha => of_decide_eq_true (List.all_eq_true.1 h2 a ha)) _ h3 M hM P (pt ph) hph
      (table_ok h4 h5 h6) h5 h6
  case X =>
    simp only [NS.legsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlen, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine x_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) hlabs hlen ys h1 h2 ?_ M (2 ^ k)
      (M / 2 ^ k) rfl hq hM P (pt ph) hph (table_ok h4 h2 h5) h5
    refine List.all_eq_true.2 fun y hy => ?_
    have h6 := List.all_eq_true.1 h3 y hy
    rw [testBit_maskOf] at h6
    have h7 : fold y ∉ (own.map Prod.fst).map fold := by simpa using h6
    rw [lookup_none fun hm => h7 (List.mem_map.2 ⟨y, hm, rfl⟩)]
    rfl
  case F =>
    simp only [NS.legsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlen, hq⟩, h1⟩, h2⟩ := h
    have ho : outs.headD 0 ∈ outs ++ ins := by rw [h1]; simp
    have hi : ins.headD 0 ∈ outs ++ ins := by rw [h2]; simp
    have hle := fun l hx => of_decide_eq_true (List.all_eq_true.1 hlen l hx)
    exact f_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) _ _ h1 h2 (hlabs _ ho) (hlabs _ hi)
      (hle _ ho) (hle _ hi) M (2 ^ k) (M / 2 ^ k) rfl hq hM
  case B =>
    simp only [NS.partsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact b_frag E σ own labs dig hown hσ _ rfl k ph (hd k) (hd ph) _ _ _ h1 h2
      (hlabs _ (by rw [h1]; simp)) (hlabs _ (by rw [h2]; simp)) (hlabs _ (by rw [h2]; simp))
      h3 h4 h5 M
  case S =>
    simp only [NS.partsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact s_frag E σ own labs dig hown hσ _ rfl k ph (hd k) (hd ph) _ _ _ h2 h1
      (hlabs _ (by rw [h1]; simp)) (hlabs _ (by rw [h2]; simp)) (hlabs _ (by rw [h2]; simp))
      h3 h4 h5 M
  all_goals exact absurd h (by simp)

theorem NS.allOK_append {M : ℕ} {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ} {pt : ℕ → List ℕ}
    {a b : List NS} (h1 : NS.allOK M own labs dig pt a = true)
    (h2 : NS.allOK M own labs dig pt b = true) : NS.allOK M own labs dig pt (a ++ b) = true := by
  unfold NS.allOK at *
  rw [List.all_append, h1, h2]; rfl

theorem NS.allOK_filter {M : ℕ} {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    {pt : ℕ → List ℕ} {f : NS → Bool} {a b : List NS}
    (h1 : NS.allOK M own labs dig pt (a.filter f) = true)
    (h2 : NS.allOK M own labs dig pt (b.filter f) = true) :
    NS.allOK M own labs dig pt ((a ++ b).filter f) = true := by
  rw [List.filter_append]
  exact NS.allOK_append h1 h2

/-- The `node` field of a `NetPSD` whose fragments come from the list `ss`. -/
theorem nodes_sound (E : Env) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (M : ℕ) (hM : 0 < M) (pt : ℕ → List ℕ)
    (hd : ∀ k, E.dimv k = 2 ^ k)
    (hph : ∀ i v, E.phase i v = (((pt i).getD v 0 : ℕ) : ℝ) / M) (ss : List NS)
    (h : NS.allOK M own labs dig pt ss = true) :
    ∀ p ∈ ss.map (NS.pair M dig), ∀ σ, (∀ l ∈ labs, σ l < 2 ^ (dig l).length) →
      ArchytasZX.val E σ p.1 = fval M p.2 (dbits own σ) := by
  intro p hp σ hσ
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  exact NS.sound E σ own labs dig hown hσ M hM pt hd s (hph _) (List.all_eq_true.1 h s hs)

/-- `nodes_sound` with the phase table wrong at the indices `bad`, `rs` the nodes that read them. -/
theorem nodes_sound_off (E : Env) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (M : ℕ) (hM : 0 < M) (pt : ℕ → List ℕ)
    (hd : ∀ k, E.dimv k = 2 ^ k) (bad : List ℕ)
    (hph : ∀ i v, i ∉ bad → E.phase i v = (((pt i).getD v 0 : ℕ) : ℝ) / M) (ss rs : List NS)
    (hr : (ss.filter fun s => decide (s.phi ∈ bad)) = rs)
    (hx : ∀ s ∈ rs, ∀ σ, (∀ l ∈ labs, σ l < 2 ^ (dig l).length) →
      ArchytasZX.val E σ s.node = fval M (s.frag M dig) (dbits own σ))
    (h : NS.allOK M own labs dig pt (ss.filter fun s => decide (s.phi ∉ bad)) = true) :
    ∀ p ∈ ss.map (NS.pair M dig), ∀ σ, (∀ l ∈ labs, σ l < 2 ^ (dig l).length) →
      ArchytasZX.val E σ p.1 = fval M p.2 (dbits own σ) := by
  intro p hp σ hσ
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  by_cases hb : s.phi ∈ bad
  · exact hx s (hr ▸ List.mem_filter.2 ⟨hs, decide_eq_true hb⟩) σ hσ
  · exact NS.sound E σ own labs dig hown hσ M hM pt hd s (fun v => hph _ v hb)
      (List.all_eq_true.1 h s (List.mem_filter.2 ⟨hs, decide_eq_true hb⟩))

theorem nodes_fst (M : ℕ) (dig : ℕ → List ℕ) (ss : List NS) :
    ss.map NS.node = (ss.map (NS.pair M dig)).map Prod.fst := by
  rw [List.map_map]; rfl

theorem NS.frag_c (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : (s.frag M dig).c = (rt 2)⁻¹ ^ s.ex := by
  obtain ⟨kind, outs, ins, k, ph, ys, P⟩ := s
  cases kind <;> first | exact (pow_zero _).symm | rfl

theorem nodes_c (M : ℕ) (dig : ℕ → List ℕ) : ∀ ss : List NS,
    (joinAll ((ss.map (NS.pair M dig)).map Prod.snd)).c = (rt 2)⁻¹ ^ (ss.map NS.ex).sum
  | [] => by simp [joinAll, Frag.unit]
  | s :: ss => by
    rw [joinAll_c, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, ← joinAll_c,
      nodes_c M dig ss, List.map_cons, List.sum_cons, pow_add]
    exact congrArg (· * _) (NS.frag_c M dig s)

end ArchytasZX.PSem
