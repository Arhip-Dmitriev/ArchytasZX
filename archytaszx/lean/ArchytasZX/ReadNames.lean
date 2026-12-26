/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadPieces

/-!
# Names to places by tables

`fin_by`: `Src.fin` of a text without boxes from a table of its names, the order of the names and a
mask of the legs in use. `readC_by`: the reader in steps, words, lines and places.
-/

namespace ArchytasZX.Read

open DBridge KRec

/-- Bit `k` of `U`. -/
def bitK (U k : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight U k) 2) 1

theorem bitK_eq (U k : ℕ) : bitK U k = U.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.2 (by rw [bitK, Nat.beq_eq, decide_eq_true_eq]; rfl)

/-- The ports as bits. -/
def mask (P : ℕ) (l : List Port) : ℕ := l.foldr (fun p u => Nat.lor (Nat.pow 2 (pkey P p)) u) 0

theorem mask_bit (P k : ℕ) : ∀ l : List Port, bitK (mask P l) k = true ↔ ∃ p ∈ l, pkey P p = k
  | [] => by simp [mask, bitK_eq]
  | q :: l => by
    have ih := mask_bit P k l
    rw [bitK_eq] at ih ⊢
    have e : mask P (q :: l) = 2 ^ pkey P q ||| mask P l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    simp

theorem free_mask {P : ℕ} {N : List DNode} {l : List Port} (hl : ∀ p ∈ l, p.pos < P)
    (hN : ∀ n ∈ N, n.outs.length ≤ P ∧ n.ins.length ≤ P) (o : Bool) :
    (N.flatMap (legsOn o)).filter (fun p => decide (p ∉ l)) =
      (N.flatMap (legsOn o)).filter fun p => !bitK (mask P l) (pkey P p) := by
  refine List.filter_congr fun p hp => ?_
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  have hq : p.pos < P := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    have := hN n hn
    have hk := List.mem_range.1 hk
    show k < P
    cases o <;> simp at hk <;> omega
  refine Bool.eq_iff_iff.2 ?_
  rw [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, mask_bit, not_iff_not]
  exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, hq', e⟩ => pkey_inj P q p (hl q hq') hq e ▸ hq'⟩

/-- The nodes of `S`: their names by `ν` are names, at most `P` legs on a side, `G` the discards. -/
def nodesB (ν : ℕ → ℕ) (P G : ℕ) (S : Src) : Bool :=
  S.nodes.all fun n => named (ν n.id) && (Nat.ble n.outs.length P && (Nat.ble n.ins.length P &&
    (bitK G n.id == decide (n.kind = .G))))

/-- `p` is a port of one of `N` nodes, below `P`. -/
def portB (N P : ℕ) (p : Port) : Bool := Nat.blt p.node N && Nat.blt p.pos P

/-- The wires and the boundary lines; no wire joins two discards; no box, one scalar line. -/
def restB (N P G : ℕ) (O I : List Port) (S : Src) : Bool :=
  (S.wires.all fun w => portB N P w.1 && (portB N P w.2 && !(bitK G w.1.node && bitK G w.2.node))) &&
    ((O ++ I).all (portB N P) && (S.boxes.isEmpty && (S.links.isEmpty && (S.each.isEmpty &&
      (decide S.io.Nodup && Nat.ble S.scalar.length 1)))))

theorem fin_by (nm : Tr) (nw w : ℕ) (σ ρ : Tr) (P c U G : ℕ) (a S : Src) (O I : List Port)
    (h1 : a = Src.ren (acc nm nw) { S with outs := O, ins := I })
    (h2 : goJ (acc nm nw) (acc σ w) (acc ρ w) S.nodes.length S.nodes 0 1 c = true)
    (h3 : nodesB (acc nm nw) P G S = true) (h4 : restB S.nodes.length P G O I S = true)
    (h5 : mask P (O ++ I ++ S.wires.flatMap fun w => [w.1, w.2]) = U)
    (h6 : (if true ∈ S.io then O else
      (S.nodes.flatMap (legsOn true)).filter fun p => !bitK U (pkey P p)) = S.outs)
    (h7 : (if false ∈ S.io then I else
      (S.nodes.flatMap (legsOn false)).filter fun p => !bitK U (pkey P p)) = S.ins) :
    a.fin = some S := by
  obtain ⟨i1, -, i3, i4⟩ := goJ_ok _ _ _ _ h2
  simp only [Nat.zero_add, Nat.zero_le, true_implies] at i3 i4
  simp only [nodesB, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h3
  simp only [restB, portB, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h4
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := h4
  have hid : S.nodes.map (·.id) = List.range S.nodes.length := by rw [i1, List.range_eq_range']
  have hidx : ∀ i (hi : i < S.nodes.length), S.nodes[i].id = i := fun i hi => by
    have := congrArg (·[i]?) hid
    simpa [hi] using this
  have hG : ∀ p : Port, (S.nodes[p.node]?.map (·.kind)) = some .G → bitK G p.node = true := fun p e => by
    rcases h : S.nodes[p.node]? with _ | n
    · simp [h] at e
    · obtain ⟨hp, hn⟩ := List.getElem?_eq_some_iff.1 h
      have := (h3 n (hn ▸ List.getElem_mem hp)).2.2.2
      rw [← hn, hidx _ hp, hn] at this
      rw [this]
      simpa [h] using e
  have hl : ∀ p ∈ O ++ I ++ S.wires.flatMap fun w => [w.1, w.2], p.pos < P := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact (w2 p hp).2
    · obtain ⟨w, hw, hp⟩ := List.mem_flatMap.1 hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (w1 w hw).1.2
      · exact (w1 w hw).2.1.2
  have hm := free_mask hl fun n hn => ⟨(h3 n hn).2.1, (h3 n hn).2.2.1⟩
  rw [h1]
  refine fin_ren_free (fun n hn => (h3 n hn).1) hid (fun i hi j hj e => ?_) w3 w4 w5 w6 w7
    (fun w hw => ⟨(w1 w hw).1.1, (w1 w hw).2.1.1⟩)
    (fun p hp => (w2 p (List.mem_append_left _ hp)).1) (fun p hp => (w2 p (List.mem_append_right _ hp)).1)
    (fun w hw e => ?_) (by rw [Src.free, hm, h5]; exact h6) (by rw [Src.free, hm, h5]; exact h7)
  · obtain ⟨a1, a2, -⟩ := i3 i hi
    obtain ⟨b1, b2, -⟩ := i3 j hj
    rcases Nat.lt_trichotomy (acc ρ w i) (acc ρ w j) with g | g | g
    · have := i4 _ _ g b1
      rw [a2, b2] at this; omega
    · rw [← g, a2] at b2; exact b2
    · have := i4 _ _ g a1
      rw [a2, b2] at this; omega
  · have := hG _ e.1
    have := hG _ e.2
    rcases (w1 w hw).2.2 with h | h <;> simp_all

/-- The conditions of the reader on the values and names. -/
def readB (ps own : List (ℕ × ℕ)) (l : List Char) (ls : List (List Tok)) (a : Src) : Bool :=
  decide (ps.map (·.1)).Nodup && (clear l ls ps own && a.boxes.isEmpty)

theorem readC_by (cs : List (ℕ × ℕ)) (l : List Char) (TT : List Tok) (own : List (ℕ × ℕ)) (a S : Src)
    (h1 : lexK l 0 0 0 = TT) (h2 : (lines TT).flatMap param = own)
    (h4 : block (cs ++ own) (lines TT) = some a) (h5 : readB (cs ++ own) own l (lines TT) a = true)
    (h6 : a.fin = some S) : readC cs l = some S := by
  subst h2
  rw [lexK_eq] at h1
  simp only [readB, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨h7, h8, h9⟩ := h5
  unfold readC
  simp only [h1, h4]
  rw [if_pos ⟨h7, h8⟩]
  simp only [Option.bind_some, h9, Bool.true_or, if_true, h6]

/-! ## Discards -/

def isG : Kind → Bool
  | .G => true
  | _ => false

def isF : Kind → Bool
  | .F => true
  | _ => false

theorem isG_eq (k : Kind) : isG k = decide (k = .G) := by cases k <;> rfl

theorem isF_eq (k : Kind) : isF k = decide (k = .F) := by cases k <;> rfl

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_eq])

/-- The place of the node with id `i`, the length without one. -/
def atK (l : List DNode) (i : ℕ) : ℕ :=
  List.rec 0 (fun n _ r => bif Nat.beq n.id i then 0 else Nat.succ r) l

theorem atK_eq (l : List DNode) (i : ℕ) : atK l i = l.findIdx fun n => decide (n.id = i) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have e : atK (n :: l) i = bif Nat.beq n.id i then 0 else Nat.succ (atK l i) := rfl
    rw [e, ih, List.findIdx_cons, beq_dec]
    cases decide (n.id = i) <;> rfl

/-- `Src.dbl` by comparisons that the kernel computes. -/
def Src.dblK (s : Src) : Src :=
  let N := s.nodes.filter fun n => !isG n.kind
  let fs := N.filter fun n => isF n.kind
  let gs := s.nodes.filter fun n => isG n.kind && (s.outs ++ s.ins).any fun p => Nat.beq p.node n.id
  let has (l : List DNode) (i : ℕ) : Bool := l.any fun n => Nat.beq n.id i
  let at_ (l : List DNode) (i : ℕ) : ℕ := atK l i
  let F (i j : ℕ) : ℕ := 2 * N.length + 2 * at_ fs i + j
  let C (i : ℕ) : ℕ := 2 * N.length + 2 * fs.length + at_ gs i
  let c0 (p : Port) : Port := if has gs p.node then ⟨C p.node, p.out, 0⟩
    else { p with node := at_ N p.node }
  let c1 (p : Port) : Port := if has gs p.node then ⟨C p.node, p.out, 1⟩
    else if p.out && has fs p.node then ⟨F p.node 1, true, 0⟩
    else { p with node := N.length + at_ N p.node }
  { s with
    nodes := N.map (fun n => { n with id := at_ N n.id }) ++
      N.map (fun n => { n with id := N.length + at_ N n.id, ph := match n.kind with
        | .Z | .ZW => n.ph + 1
        | .X => n.ph + 2
        | _ => n.ph }) ++
      fs.flatMap (fun n => [{ n with id := F n.id 0 }, { n with id := F n.id 1 }]) ++
      gs.map fun n =>
        ⟨C n.id, .Z, n.dim, 0, n.outs.flatMap fun d => [d, d], n.ins.flatMap fun d => [d, d]⟩
    wires := s.wires.flatMap (fun w =>
        if s.nodes.any fun n => Nat.beq n.id w.1.node && isG n.kind then [(c0 w.2, c1 w.2)]
        else if s.nodes.any fun n => Nat.beq n.id w.2.node && isG n.kind then [(c0 w.1, c1 w.1)]
        else [(c0 w.1, c0 w.2), (c1 w.1, c1 w.2)]) ++
      fs.flatMap fun n => [(⟨N.length + at_ N n.id, true, 0⟩, ⟨F n.id 0, false, 0⟩),
        (⟨F n.id 0, true, 0⟩, ⟨F n.id 1, false, 0⟩)]
    outs := s.outs.map c0 ++ s.outs.map c1
    ins := s.ins.map c0 ++ s.ins.map c1 }

theorem dblK_eq (s : Src) : s.dblK = s.dbl := by
  simp only [Src.dblK, Src.dbl, isG_eq, isF_eq, beq_dec, atK_eq, Bool.decide_and, decide_not,
    Bool.decide_eq_true]
  all_goals rfl

/-- `chkP` for a doubled text. -/
noncomputable def chkD (T : Tab) (dv : ℕ → ℕ) (PL : List PhC) (sc : List Ex) (ec : List (Ex × ℕ))
    (g : Bool) (D : Diagram) (S X : Src) : Bool :=
  andK (ownB S.phases sc ec g S) (andK S.onceb
    (andK (decide (X.boxes = [])) (chk T dv (phbL PL dv S) X.dia D)))

theorem chkP_dbl (T : Tab) (dv : ℕ → ℕ) (PL : List PhC) (sc : List Ex) (ec : List (Ex × ℕ))
    (g : Bool) (D : Diagram) (S X : Src) (h : S.dblK = X) (k : chkD T dv PL sc ec g D S X = true) :
    chkP T dv PL sc ec true g D (some S) = true := by
  subst h
  rw [dblK_eq] at k
  exact k

end ArchytasZX.Read
