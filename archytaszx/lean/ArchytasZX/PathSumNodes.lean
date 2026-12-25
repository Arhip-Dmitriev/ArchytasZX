/-
Copyright 2026 Arkhip A. Dmitriev. Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumDigits

/-! # The node facts of a digit network by one check over the node list -/

namespace ArchytasZX.PSem

open ArchytasZX

/-- The one digit of label `l`: entry `l` below `nb`, else entry `l - off + nb`, of the table
`T` of `w`-bit numbers. -/
def digP (w nb off T l : ℕ) : List ℕ :=
  [(T >>> (w * bif l.blt nb then l else l - off + nb)) % 2 ^ w]

/-- A Z, X or F node on `2^k`, the labels or fresh digits `ys` and the phase terms `P` of its
fragment. -/
structure NS where
  kind : Kind
  outs : List ℕ
  ins : List ℕ
  k : ℕ
  ph : ℕ
  ys : List ℕ
  P : Poly

namespace NS

def node (s : NS) : Node := ⟨s.kind, s.outs, s.ins, s.k, s.ph⟩

noncomputable def frag (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : Frag :=
  match s.kind with
  | .Z => zFragD dig s.ys (s.outs ++ s.ins) s.P
  | .X => xFragD M (2 ^ s.k) s.k dig s.P s.ys s.outs s.ins
  | _ => fFragD M (2 ^ s.k) s.k dig (s.outs.headD 0) (s.ins.headD 0)

/-- The exponent of `(rt 2)⁻¹` in the fragment's constant. -/
def ex (s : NS) : ℕ :=
  match s.kind with
  | .Z => 0
  | .X => s.k * (s.outs.length + s.ins.length)
  | _ => s.k

noncomputable def pair (M : ℕ) (dig : ℕ → List ℕ) (s : NS) : Node × Frag := (s.node, s.frag M dig)

/-- The side conditions of one node, `lm` and `om` the bit masks of the labels and digits. -/
def ok (M : ℕ) (dig : ℕ → List ℕ) (pt : ℕ → List ℕ) (lm om : ℕ) (s : NS) : Bool :=
  (s.outs ++ s.ins).all (fun l => lm.testBit l) && lensOK dig s.k (s.outs ++ s.ins) &&
    decide (M = 2 ^ s.k * (M / 2 ^ s.k)) &&
    match s.kind with
    | .Z => decide (s.ys.length = s.k) && s.ys.all (fun a => decide (a ∈ s.outs ++ s.ins)) &&
        decide ((s.outs ++ s.ins).headD 0 ∈ s.outs ++ s.ins) &&
        tableOK M (anchorD dig s.ys) s.P (pt s.ph) && decide (anchorD dig s.ys).Nodup &&
        s.P.all (fun t => t.1.all fun x => decide (x ∈ anchorD dig s.ys))
    | .X => decide (s.ys.length = s.k) && decide s.ys.Nodup &&
        s.ys.all (fun y => !om.testBit y) && tableOK M s.ys s.P (pt s.ph) &&
        s.P.all (fun t => t.1.all fun x => decide (x ∈ s.ys))
    | .F => decide (s.outs = [s.outs.headD 0]) && decide (s.ins = [s.ins.headD 0])
    | _ => false

/-- `ok` at every node. -/
def allOK (M : ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ) (pt : ℕ → List ℕ)
    (ss : List NS) : Bool :=
  ss.all (ok M dig pt (maskOf labs 0) (maskOf (own.map Prod.fst) 0))

end NS

theorem lookup_none {y : ℕ} : ∀ {own : Own}, y ∉ own.map Prod.fst → List.lookup y own = none
  | [], _ => rfl
  | (a, b) :: own, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have h1 : (y == a) = false := by simpa using h.1
    simp only [List.lookup, h1]
    exact lookup_none h.2

theorem NS.sound (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (M : ℕ) (hM : 0 < M) (pt : ℕ → List ℕ) (hd : ∀ k, E.dimv k = 2 ^ k)
    (hph : ∀ i v, E.phase i v = (((pt i).getD v 0 : ℕ) : ℝ) / M) (s : NS)
    (h : s.ok M dig pt (maskOf labs 0) (maskOf (own.map Prod.fst) 0) = true) :
    ArchytasZX.val E σ s.node = fval M (s.frag M dig) (dbits own σ) := by
  obtain ⟨kind, outs, ins, k, ph, ys, P⟩ := s
  simp only [NS.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hlen⟩, hq⟩, h⟩ := h
  have hlabs : ∀ l ∈ outs ++ ins, l ∈ labs := fun l hx => by
    simpa [testBit_maskOf] using List.all_eq_true.1 hl l hx
  cases kind
  case Z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact z_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) hlabs hlen ys h1
      (fun a ha => of_decide_eq_true (List.all_eq_true.1 h2 a ha)) _ h3 M hM P (pt ph) (hph ph)
      h4 h5 h6
  case X =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine x_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) hlabs hlen ys h1 h2 ?_ M (2 ^ k)
      (M / 2 ^ k) rfl hq hM P (pt ph) (hph ph) h4 h5
    refine List.all_eq_true.2 fun y hy => ?_
    have h6 := List.all_eq_true.1 h3 y hy
    rw [testBit_maskOf] at h6
    rw [lookup_none (by simpa using h6)]
    rfl
  case F =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have ho : outs.headD 0 ∈ outs ++ ins := by rw [h1]; simp
    have hi : ins.headD 0 ∈ outs ++ ins := by rw [h2]; simp
    have hle := fun l hx => of_decide_eq_true (List.all_eq_true.1 hlen l hx)
    exact f_frag_dig E σ own labs dig hown hσ _ rfl k (hd k) _ _ h1 h2 (hlabs _ ho) (hlabs _ hi)
      (hle _ ho) (hle _ hi) M (2 ^ k) (M / 2 ^ k) rfl hq hM
  all_goals exact absurd h (by simp)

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
  exact NS.sound E σ own labs dig hown hσ M hM pt hd hph s (List.all_eq_true.1 h s hs)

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
