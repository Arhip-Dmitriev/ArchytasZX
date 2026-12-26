/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Read
import ArchytasZX.ReadRel
import ArchytasZX.ReadPlace
import ArchytasZX.KRec
import ArchytasZX.Port
import ArchytasZX.PathSumDigits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The match, computed

`chk` compares a read text with an exported diagram in one pass over the nodes and one over the
wires; `side_ok` reads `Side` from it and `same_of` joins two sides with a proof of `DEqual`.
-/

namespace ArchytasZX.Read

open DBridge KRec

theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl

theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

noncomputable def eqL (f : ℕ → ℕ) (a b : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun b => List.rec true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec false (fun y b _ => andK (Nat.blt 0 x) (andK (Nat.beq x (f y)) (ih b))) b) a b

theorem eqL_ok {f g : ℕ → ℕ} (hg : ∀ x, 0 < x → g x = x) : ∀ a b : List ℕ, eqL f a b = true →
    a.map g = b.map f
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | x :: a, y :: b, h => by
    have h' : andK (Nat.blt 0 x) (andK (Nat.beq x (f y)) (eqL f a b)) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h'
    rw [List.map_cons, List.map_cons, hg x h'.1, h'.2.1, eqL_ok hg a b h'.2.2]

/-- The phase indices `a` of the text and `b` of the diagram, by the kind. -/
noncomputable def phK (dv : ℕ → ℕ) (phb : Bool → ℕ → ℕ → ℕ → Bool) (k : Kind) (d a b : ℕ) : Bool :=
  zxf k (phb false d a b) (phb false d a b) true
    (Kind.rec false false true true true true (andK (Nat.blt 0 a) (Nat.beq a (dv b)))
      (andK (Nat.blt 0 a) (Nat.beq a (dv b))) false (phb true d a b)
      (fun _ => false) (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
      (fun _ _ _ => false) false k)

/-- The nodes pair up, both ids increasing; the legs of `ns` number `c`. -/
noncomputable def goN (ν dv : ℕ → ℕ) (phb : Bool → ℕ → ℕ → ℕ → Bool) (ms ns : List DNode) :
    ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List DNode → ℕ → ℕ → ℕ → Bool)
    (fun ns _ _ c => List.rec (Nat.beq c 0) (fun _ _ _ => false) ns)
    (fun m _ ih ns => List.rec (fun _ _ _ => false) (fun n ns _ lo la c =>
      andK (Nat.ble lo n.id) (andK (Nat.ble la m.id) (andK (Nat.beq m.id (ν n.id))
      (andK (kindK m.kind n.kind) (andK (Nat.blt 0 m.dim) (andK (Nat.beq m.dim (dv n.dim)) (andK (eqL dv m.outs n.outs)
      (andK (eqL dv m.ins n.ins) (andK (phK dv phb n.kind n.dim m.ph n.ph)
      (andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) c)
        (ih ns (Nat.succ n.id) (Nat.succ m.id) (Nat.sub c (Nat.add (lenK n.outs) (lenK n.ins))))))))))))))
      ns) ms ns

structure NodesOK (E' E : Env) (ν : ℕ → ℕ) (lo la c : ℕ) (ms ns : List DNode) : Prop where
  all : List.Forall₂ (NodeR ν E' E) ms ns
  inc : ns.Pairwise fun a b => a.id < b.id ∧ ν a.id < ν b.id
  lo : ∀ n ∈ ns, lo ≤ n.id ∧ la ≤ ν n.id
  sum : (ns.map fun n => n.outs.length + n.ins.length).sum = c

/-- What `phb` accepts, phases (`false`) and weights (`true`), agrees below the dimension. -/
def PhbOK (E' E : Env) (phb : Bool → ℕ → ℕ → ℕ → Bool) : Prop :=
  (∀ d a b, phb false d a b = true → ∀ k < E.dimv d, ex (E'.phase a k) = ex (E.phase b k)) ∧
  ∀ d a b, phb true d a b = true → ∀ k < E.dimv d, E'.coef a k = E.coef b k

theorem goN_ok {E' E : Env} {ν dv : ℕ → ℕ} {phb : Bool → ℕ → ℕ → ℕ → Bool} (hd : E.dimv = dv)
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb) :
    ∀ (ms ns : List DNode) (lo la c : ℕ), goN ν dv phb ms ns lo la c = true →
      NodesOK E' E ν lo la c ms ns
  | [], [], lo, la, c, h => ⟨.nil, .nil, by simp, by simpa using (Nat.eq_of_beq_eq_true h).symm⟩
  | [], _ :: _, _, _, _, h => absurd h Bool.false_ne_true
  | _ :: _, [], _, _, _, h => absurd h Bool.false_ne_true
  | m :: ms, n :: ns, lo, la, c, h => by
    have h' : andK _ (andK _ (andK _ (andK _ (andK _ (andK _ (andK _ (andK _ (andK _ (andK _
      (goN ν dv phb ms ns _ _ _)))))))))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, lenK_eq] at h'
    obtain ⟨h1, h2, h3, h4, h0, h5, h6, h7, h8, h9, h10⟩ := h'
    have ih := goN_ok hd hg hp ms ns _ _ _ h10
    have hk := kindK_ok _ _ h4
    refine ⟨.cons ⟨h3, hk, by rw [hd, hg _ h0]; exact h5, by rw [hd]; exact eqL_ok hg _ _ h6,
      by rw [hd]; exact eqL_ok hg _ _ h7, ?_⟩ ih.all, .cons (fun b hb => ?_) ih.inc, ?_, ?_⟩
    · unfold PhR
      obtain ⟨i, k, d, ph, os, is⟩ := n
      cases k <;> first
        | exact trivial
        | exact absurd h8 Bool.false_ne_true
        | exact hp.1 _ _ _ h8
        | exact hp.2 _ _ _ h8
        | (have h8' : andK (Nat.blt 0 m.ph) (Nat.beq m.ph (dv ph)) = true := h8
           simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h8'
           rw [hd, hg _ h8'.1]; exact h8'.2)
    · have := ih.lo b hb
      simp only [Nat.succ_le_iff] at this
      exact ⟨this.1, h3 ▸ this.2⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨h1, h3 ▸ h2⟩
      · have := ih.lo b hb
        exact ⟨by have := this.1; simp only [Nat.succ_eq_add_one] at this; omega,
          by have := this.2; simp only [Nat.succ_eq_add_one] at this; omega⟩
    · rw [List.map_cons, List.sum_cons, ih.sum]
      simp only [Nat.add_eq, Nat.sub_eq] at h9 ⊢
      omega

/-- The port `p` is the port of key `k`, renamed. -/
noncomputable def isP (ν : ℕ → ℕ) (P : ℕ) (p : Port) (k : ℕ) : Bool :=
  andK (Nat.beq p.node (ν (Nat.div k (2 * P)))) (andK (Nat.beq p.pos (Nat.mod k P))
    (Bool.rec (Nat.beq (Nat.mod (Nat.div k P) 2) 1) (Nat.beq (Nat.mod (Nat.div k P) 2) 0) p.out))

theorem isP_ok {ν : ℕ → ℕ} {P : ℕ} {p q : Port} (hq : q.pos < P) (h : isP ν P p (pkey P q) = true) :
    p = renP ν q := by
  obtain ⟨a, o, k⟩ := p
  obtain ⟨b, o', k'⟩ := q
  simp only at hq
  have hP : 0 < P := by omega
  simp only [isP, andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : pkey P ⟨b, o', k'⟩ / P = 2 * b + (if o' then 0 else 1) := by
    unfold pkey
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hq, Nat.zero_add]
  have e2 : pkey P ⟨b, o', k'⟩ % P = k' := by
    unfold pkey
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have e3 : pkey P ⟨b, o', k'⟩ / (2 * P) = b := by
    rw [Nat.mul_comm 2 P, ← Nat.div_div_eq_div_mul, e1]
    split_ifs <;> omega
  simp only [ndiv, nmod, e1, e2, e3] at h1 h2 h3
  subst h1 h2
  cases o <;> cases o' <;> simp_all [renP] <;> omega

/-- `pk j` is the key pair of wire `j`, from `j`. -/
noncomputable def goD (pk : ℕ → ℕ) (P K : ℕ) (ws : List (Port × Port)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih j => andK (Nat.blt w.1.pos P) (andK (Nat.blt w.2.pos P) (andK (Nat.blt (pkey P w.1) (2 ^ K))
      (andK (Nat.beq (pk j) (Nat.add (pkey P w.1) (Nat.mul (2 ^ K) (pkey P w.2)))) (ih (Nat.succ j)))))) ws

theorem goD_ok {pk : ℕ → ℕ} {P K : ℕ} : ∀ (ws : List (Port × Port)) (a : ℕ),
    goD pk P K ws a = true → ∀ i (h : i < ws.length), ws[i].1.pos < P ∧ ws[i].2.pos < P ∧
      pk (a + i) % 2 ^ K = pkey P ws[i].1 ∧ pk (a + i) / 2 ^ K = pkey P ws[i].2
  | [], _, _, i, h => absurd h (by simp)
  | w :: ws, a, h, i, hi => by
    have h' : andK _ (andK _ (andK _ (andK _ (goD pk P K ws _)))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero, h4]
      refine ⟨h1, h2, ?_, ?_⟩
      · show (pkey P w.1 + 2 ^ K * pkey P w.2) % 2 ^ K = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      · show (pkey P w.1 + 2 ^ K * pkey P w.2) / 2 ^ K = _
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h3, Nat.zero_add]
    | succ i =>
      have := goD_ok ws _ h5 i (by simpa using hi)
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The text's wires from `j` are the wires `π j`, turned where `sw j`; `ρ` undoes `π`. -/
noncomputable def goW (ν pk π ρ : ℕ → ℕ) (sw : ℕ → Bool) (P K W : ℕ) (ws : List (Port × Port)) :
    ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun j => Nat.beq j W)
    (fun w _ ih j => andK (Nat.blt (π j) W) (andK (Nat.beq (ρ (π j)) j) (andK
      (ifK (sw j)
        (andK (isP ν P w.2 (Nat.mod (pk (π j)) (2 ^ K))) (isP ν P w.1 (Nat.div (pk (π j)) (2 ^ K))))
        (andK (isP ν P w.1 (Nat.mod (pk (π j)) (2 ^ K))) (isP ν P w.2 (Nat.div (pk (π j)) (2 ^ K)))))
      (ih (Nat.succ j))))) ws

theorem goW_ok {ν pk π ρ : ℕ → ℕ} {sw : ℕ → Bool} {P K W : ℕ} : ∀ (ws : List (Port × Port)) (a : ℕ),
    goW ν pk π ρ sw P K W ws a = true → a + ws.length = W ∧ ∀ i (h : i < ws.length),
      π (a + i) < W ∧ ρ (π (a + i)) = a + i ∧
      ∀ u v : Port, u.pos < P → v.pos < P → pk (π (a + i)) % 2 ^ K = pkey P u →
        pk (π (a + i)) / 2 ^ K = pkey P v → ws[i] = swapIf (sw (a + i)) (renP ν u, renP ν v)
  | [], a, h => ⟨Nat.eq_of_beq_eq_true h, fun i h => absurd h (by simp)⟩
  | w :: ws, a, h => by
    have h' : andK _ (andK _ (andK _ (goW ν pk π ρ sw P K W ws _))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, ifK_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    obtain ⟨i1, i2⟩ := goW_ok ws _ h4
    refine ⟨by rw [List.length_cons]; simp only [Nat.succ_eq_add_one] at i1; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨h1, h2, fun u v hu hv e1 e2 => ?_⟩
      simp only [Nat.add_zero, List.getElem_cons_zero] at *
      cases hs : sw a <;>
        simp only [hs, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, ndiv, nmod,
          e1, e2] at h3 <;>
        exact Prod.ext (by first | exact isP_ok hu h3.1 | exact isP_ok hv h3.2)
          (by first | exact isP_ok hv h3.2 | exact isP_ok hu h3.1)
    | succ i =>
      have := i2 i (by simpa using hi)
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The ports `ps` are `qs` renamed. -/
def eqP (ν : ℕ → ℕ) (ps qs : List Port) : Bool := decide (ps = qs.map (renP ν))

/-- The tables: names, wire keys, wire order, its inverse, turned wires, and widths. -/
structure Tab where
  nm : Tr
  nw : ℕ
  wk : Tr
  pi : Tr
  ro : Tr
  sw : ℕ
  P : ℕ
  K : ℕ
  W : ℕ
  J : ℕ
  c : ℕ

noncomputable def Tab.ν (T : Tab) : ℕ → ℕ := acc T.nm T.nw
noncomputable def Tab.pk (T : Tab) : ℕ → ℕ := acc T.wk (2 * T.K)
noncomputable def Tab.π (T : Tab) : ℕ → ℕ := acc T.pi T.J
noncomputable def Tab.ρ (T : Tab) : ℕ → ℕ := acc T.ro T.J
noncomputable def Tab.s (T : Tab) (j : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight T.sw j) 2) 1

noncomputable def chk (T : Tab) (dv : ℕ → ℕ) (phb : Bool → ℕ → ℕ → ℕ → Bool) (X D : Diagram) : Bool :=
  andK (goN T.ν dv phb X.nodes D.nodes 0 0 T.c) (andK (goD T.pk T.P T.K D.wires 0)
    (andK (goW T.ν T.pk T.π T.ρ T.s T.P T.K T.W X.wires 0) (andK (Nat.beq (lenK D.wires) T.W)
      (andK (eqP T.ν X.outs D.outs) (andK (eqP T.ν X.ins D.ins)
        (Nat.beq (Nat.add (Nat.add (lenK D.outs) (lenK D.ins)) (Nat.mul 2 T.W)) T.c))))))

theorem matches_of_chk' {T : Tab} {dv : ℕ → ℕ} {phb : Bool → ℕ → ℕ → ℕ → Bool} {X D : Diagram}
    {E' E : Env} (hw : Wired D) (hd : E.dimv = dv)
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb)
    (h : chk T dv phb X D = true) : Matches E' X E D T.ν T.π T.s := by
  simp only [chk, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq, eqP, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have n := goN_ok hd hg hp _ _ _ _ _ h1
  obtain ⟨w1, w2⟩ := goW_ok _ _ h3
  have hD := goD_ok _ _ h2
  have hids : (D.nodes.map (·.id)).Nodup :=
    List.pairwise_map.2 (n.inc.imp fun h => Nat.ne_of_lt h.1)
  have hlen : X.wires.length = D.wires.length := by omega
  have hends : (ends D).length = D.outs.length + D.ins.length + 2 * D.wires.length := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, Diagram.bnd, List.length_append]
  refine ⟨hw, ?_, n.all, h5, h6, hlen,
    fun j hj => ?_, fun i hi j hj e => ?_, fun j hj hj' => ?_⟩
  · intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    have := List.pairwise_iff_getElem.1 n.inc
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · have := (this i j hi hj h).2; omega
    · rfl
    · have := (this j i hj hi h).2; omega
  · have := (w2 j (by omega)).1
    simpa [h4] using this
  · have a := (w2 i (by omega)).2.1
    have b := (w2 j (by omega)).2.1
    simp only [Nat.zero_add] at a b
    rw [← a, ← b, e]
  · obtain ⟨a, b, c, d⟩ := hD (T.π j) hj'
    simp only [Nat.zero_add] at c d
    have := (w2 j hj).2.2 _ _ a b (by simpa using c) (by simpa using d)
    simpa using this

theorem matches_of_chk {T : Tab} {dv : ℕ → ℕ} {phb : Bool → ℕ → ℕ → ℕ → Bool} {X D : Diagram}
    {E' E : Env} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true) (hd : E.dimv = dv)
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb)
    (h : chk T dv phb X D = true) : Matches E' X E D T.ν T.π T.s := by
  simp only [chk, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq, eqP, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have n := goN_ok hd hg hp _ _ _ _ _ h1
  obtain ⟨w1, w2⟩ := goW_ok _ _ h3
  have hD := goD_ok _ _ h2
  have hids : (D.nodes.map (·.id)).Nodup :=
    List.pairwise_map.2 (n.inc.imp fun h => Nat.ne_of_lt h.1)
  have hlen : X.wires.length = D.wires.length := by omega
  have hends : (ends D).length = D.outs.length + D.ins.length + 2 * D.wires.length := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, Diagram.bnd, List.length_append]
  refine ⟨wired_of_check hc hids (by rw [n.sum, hends, h4, ← h7]; rfl), ?_, n.all, h5, h6, hlen,
    fun j hj => ?_, fun i hi j hj e => ?_, fun j hj hj' => ?_⟩
  · intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    have := List.pairwise_iff_getElem.1 n.inc
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · have := (this i j hi hj h).2; omega
    · rfl
    · have := (this j i hj hi h).2; omega
  · have := (w2 j (by omega)).1
    simpa [h4] using this
  · have a := (w2 i (by omega)).2.1
    have b := (w2 j (by omega)).2.1
    simp only [Nat.zero_add] at a b
    rw [← a, ← b, e]
  · obtain ⟨a, b, c, d⟩ := hD (T.π j) hj'
    simp only [Nat.zero_add] at c d
    have := (w2 j hj).2.2 _ _ a b (by simpa using c) (by simpa using d)
    simpa using this

/-! ## Rational phases -/

/-- The value of a rational expression, a name `c` read as `ρ c`. -/
def Ex.rat (ρ : ℕ → ℕ) : Ex → Option ℚ
  | num n => some n
  | var c => if c = code ['p', 'i'] ∨ c = code ['I'] then none else some (ρ c)
  | neg a => (a.rat ρ).map (-·)
  | call _ _ => none
  | add a b => (a.rat ρ).bind fun x => (b.rat ρ).map (x + ·)
  | sub a b => (a.rat ρ).bind fun x => (b.rat ρ).map (x - ·)
  | mul a b => (a.rat ρ).bind fun x => (b.rat ρ).map (x * ·)
  | div a b => (a.rat ρ).bind fun x => (b.rat ρ).map (x / ·)
  | pow a b => (a.rat ρ).bind fun x => (b.rat ρ).bind fun y =>
      if y = (y.num.toNat : ℚ) then some (x ^ y.num.toNat)
      else if y = -((-y.num).toNat : ℚ) then some (x ^ (-y.num).toNat)⁻¹ else none

theorem Ex.rat_ok (ρ : ℕ → ℕ) : ∀ (e : Ex) (q : ℚ), e.rat ρ = some q → e.val (fun c => ρ c) = q
  | num n, q, h => by simp only [rat, Option.some.injEq] at h; subst h; simp [val]
  | var c, q, h => by
    simp only [rat] at h
    split_ifs at h with h1
    simp only [Option.some.injEq] at h
    subst h
    rw [not_or] at h1
    simp [val, h1.1, h1.2]
  | neg a, q, h => by
    simp only [rat, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [val, a.rat_ok ρ x hx]
  | call _ _, q, h => by simp [rat] at h
  | add a b, q, h => by
    simp only [rat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [val, a.rat_ok ρ x hx, b.rat_ok ρ y hy]
  | sub a b, q, h => by
    simp only [rat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [val, a.rat_ok ρ x hx, b.rat_ok ρ y hy]
  | mul a b, q, h => by
    simp only [rat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [val, a.rat_ok ρ x hx, b.rat_ok ρ y hy]
  | div a b, q, h => by
    simp only [rat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [val, a.rat_ok ρ x hx, b.rat_ok ρ y hy]
  | pow a b, q, h => by
    simp only [rat, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    simp only [val, a.rat_ok ρ x hx, b.rat_ok ρ y hy]
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      subst h
      rw [h1]
      generalize y.num.toNat = n
      simp
    · simp only [Option.some.injEq] at h
      subst h
      rw [h2]
      generalize (-y.num).toNat = n
      simp [Complex.cpow_neg]

/-- The phase at level `j`, rational. -/
def phaseQ (es : List (Tok × Ex)) (j : ℕ) : Option ℚ :=
  match es.find? (isAt j) with
  | some (.w c _ _, e) => e.rat fun x => if x = c then j else 0
  | _ => some 0

theorem phaseQ_ok {es : List (Tok × Ex)} {j : ℕ} {q : ℚ} (h : phaseQ es j = some q) :
    phaseAt es j = q := by
  unfold phaseQ at h
  unfold phaseAt at_
  split at h
  · next c s n e he =>
    rw [he]
    have := Ex.rat_ok _ e q h
    simp only [Nat.cast_ite, Nat.cast_zero] at this
    simp [this]
  · next hn =>
    simp only [Option.some.injEq] at h
    subst h
    split
    · next c s n e he => exact absurd he (hn c s n e)
    · simp

/-- The phases `es` in variant `v` on dimension `D`, at level `j`. -/
noncomputable def phv (es : List (Tok × Ex)) (v D j : ℕ) : ℝ :=
  if v = 0 then phaseAt es j else if v = 1 then -phaseAt es j else -phaseAt es ((D - j) % D)

/-- At each level below `D` the phases `es` in variant `v` are `q` up to whole turns. -/
def phvC (es : List (Tok × Ex)) (v D : ℕ) (q : ℕ → ℚ) : Bool :=
  (List.range D).all fun j =>
    match phaseQ es (if v = 0 ∨ v = 1 then j else (D - j) % D) with
    | some t => ((if v = 0 then t else -t) - q j).den = 1
    | none => false

theorem phvC_ok {es : List (Tok × Ex)} {v D : ℕ} {q : ℕ → ℚ} (h : phvC es v D q = true) :
    ∀ k < D, ex (phv es v D k) = ex (q k) := by
  intro k hk
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  split at this
  · next t ht =>
    have ht := phaseQ_ok ht
    have hz := of_decide_eq_true this
    refine ex_congr_int ⟨((if v = 0 then t else -t) - q k).num, ?_⟩
    have e : phv es v D k = ((if v = 0 then t else -t : ℚ) : ℝ) := by
      unfold phv
      split_ifs at ht ⊢ with h1 h2 h2 <;> simp_all
    have z := congrArg (Rat.cast : ℚ → ℝ) ((Rat.den_eq_one_iff _).1 hz)
    rw [e]
    rw [Rat.cast_sub, Rat.cast_intCast] at z
    linarith
  · exact absurd this Bool.false_ne_true

/-- The entries are single levels, each above the one before and from `j` on. -/
def rising : ℕ → List (Tok × Ex) → Bool
  | _, [] => true
  | j, (.w _ s n, _) :: es => Nat.beq s 0 && (Nat.ble j n && rising (n + 1) es)
  | _, _ :: _ => false

/-- `phvC` at the `n` levels from `j` on, for rising entries, in one pass. -/
def pass (q : ℕ → ℚ) : ℕ → ℕ → List (Tok × Ex) → Bool
  | 0, _, _ => true
  | n + 1, j, [] => decide ((q j).den = 1) && pass q n (j + 1) []
  | n + 1, j, (.w c s m, e) :: es =>
      if Nat.beq m j then
        (match e.rat fun x => if x = c then j else 0 with
          | some t => decide ((t - q j).den = 1)
          | none => false) && pass q n (j + 1) es
      else decide ((q j).den = 1) && pass q n (j + 1) ((.w c s m, e) :: es)
  | _ + 1, _, (.p _, _) :: _ => false

theorem rising_none : ∀ {es : List (Tok × Ex)} {j i : ℕ}, rising j es = true → i < j →
    es.find? (isAt i) = none
  | [], _, _, _, _ => rfl
  | (.w c s n, e) :: es, j, i, h, hi => by
    simp only [rising, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [List.find?_cons_of_neg (by simp [isAt]; omega)]
    exact rising_none h2 (by omega)
  | (.p _, _) :: _, _, _, h, _ => absurd h (by simp [rising])

theorem den_ok {t q : ℚ} (h : (t - q).den = 1) : ex (t : ℝ) = ex (q : ℝ) := by
  refine ex_congr_int ⟨(t - q).num, ?_⟩
  have z := congrArg (Rat.cast : ℚ → ℝ) ((Rat.den_eq_one_iff _).1 h)
  rw [Rat.cast_sub, Rat.cast_intCast] at z
  linarith

theorem pass_ok {q : ℕ → ℚ} : ∀ (n j : ℕ) (es : List (Tok × Ex)), rising j es = true →
    pass q n j es = true → ∀ i, j ≤ i → i < j + n → ex (phaseAt es i) = ex (q i)
  | 0, _, _, _, _, i, h1, h2 => by omega
  | n + 1, j, [], hr, h, i, h1, h2 => by
    simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have := den_ok (t := 0) (q := q j) (by rw [zero_sub, Rat.den_neg_eq_den]; exact h.1)
      simpa [phaseAt, at_] using this
    · exact pass_ok n (j + 1) [] rfl h.2 i h1 (by omega)
  | n + 1, j, (.w c s m, e) :: es, hr, h, i, h1, h2 => by
    have hr' := hr
    simp only [rising, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hr
    obtain ⟨rfl, r1, r2⟩ := hr
    unfold pass at h
    split at h
    · next hm =>
      have hm := Nat.eq_of_beq_eq_true hm
      subst hm
      simp only [Bool.and_eq_true] at h
      obtain ⟨a, b⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · split at a
        · next t ht =>
          have hp : phaseQ ((.w c 0 m, e) :: es) m = some t := by
            unfold phaseQ
            rw [List.find?_cons_of_pos (by simp [isAt])]
            exact ht
          rw [phaseQ_ok hp]
          exact den_ok (of_decide_eq_true a)
        · exact absurd a Bool.false_ne_true
      · have e1 : phaseAt ((.w c 0 m, e) :: es) i = phaseAt es i := by
          unfold phaseAt at_
          rw [List.find?_cons_of_neg (by simp [isAt]; omega)]
        rw [e1]
        exact pass_ok n (m + 1) es r2 b i h1 (by omega)
    · next hm =>
      have hm : m ≠ j := fun h => hm (by simp [h])
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hr2 : rising (j + 1) ((.w c 0 m, e) :: es) = true := by
        simp only [rising, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
        exact ⟨trivial, by omega, r2⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · have := den_ok (t := 0) (q := q j) (by rw [zero_sub, Rat.den_neg_eq_den]; exact h.1)
        have e1 : phaseAt ((.w c 0 m, e) :: es) j = 0 := by
          unfold phaseAt at_
          rw [rising_none hr2 (Nat.lt_succ_self j)]
          simp
        rw [e1]
        simpa using this
      · exact pass_ok n (j + 1) _ hr2 h.2 i h1 (by omega)
  | _ + 1, _, (.p _, _) :: _, h, _, _, _, _ => absurd h (by simp [rising])

/-- `phvC`, by one pass over a table of rising levels. -/
def phvT (es : List (Tok × Ex)) (v D : ℕ) (q : ℕ → ℚ) : Bool :=
  if Nat.beq v 0 && rising 0 es then pass q D 0 es else phvC es v D q

theorem phvT_ok {es : List (Tok × Ex)} {v D : ℕ} {q : ℕ → ℚ} (h : phvT es v D q = true) :
    ∀ k < D, ex (phv es v D k) = ex (q k) := by
  unfold phvT at h
  split at h
  · next hv =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hv
    obtain ⟨rfl, hv⟩ := hv
    intro k hk
    rw [phv, if_pos rfl]
    exact pass_ok D 0 es hv h k (Nat.zero_le k) (by omega)
  · exact phvC_ok h

/-! ## Texts -/

theorem placed_of {D : Diagram} (h : D.Good) : Placed D := h

theorem Matches.placed {ν π : ℕ → ℕ} {sw : ℕ → Bool} {E' E : Env} {X D : Diagram}
    (M : Matches E' X E D ν π sw) : Placed X := ⟨M.ids, M.once⟩

/-- `readAt` on the characters, the values by code. -/
def readC (cs : List (ℕ × ℕ)) (l : List Char) : Option Src :=
  let ls := lines (lex l 0 0 0)
  let ps := cs ++ ls.flatMap param
  if (ps.map (·.1)).Nodup ∧ clear l ls ps (ls.flatMap param) = true then
    (block ps ls).bind fun s => if (s.boxes.isEmpty || (ordered [] ls && known ls)) = true then s.fin else none
  else none

theorem codes_zip (ns : List String) (ks xs : List ℕ) (hn : ns.all isName = true)
    (hk : ns.map (fun n => code n.toList) = ks) : codes (ns.zip xs) = some (ks.zip xs) := by
  subst hk
  have h : (ns.zip xs).all (fun v => isName v.1) = true := List.all_eq_true.2 fun v hv =>
    List.all_eq_true.1 hn v.1 (List.of_mem_zip (a := v.1) (b := v.2) hv).1
  rw [codes, if_pos h, List.zip_map_left]
  rfl

/-- `readC` with the codes of `cs` given as `ks` too. -/
def readK (ks : List ℕ) (cs : List (ℕ × ℕ)) (l : List Char) : Option Src :=
  let ls := lines (lex l 0 0 0)
  let own := ls.flatMap param
  let us := ls.flatMap names
  let kk := ks ++ own.map (·.1)
  if (kk.Nodup ∧ ((gaps l 0).isSome && ls.any stated && own.all (fun e => used us e.1) &&
      kk.all (role us)) = true) then
    (block (cs ++ own) ls).bind fun s =>
      if (s.boxes.isEmpty || (ordered [] ls && known ls)) = true then s.fin else none
  else none

theorem readC_of {ks : List ℕ} {cs : List (ℕ × ℕ)} {l : List Char} {s : Src}
    (hk : cs.map (·.1) = ks) (h : readK ks cs l = some s) : readC cs l = some s := by
  subst hk
  simpa only [readK, readC, clear, List.map_append, List.all_append, List.all_map,
    Function.comp_def] using h

/-- `read` on the characters. -/
abbrev readL (l : List Char) : Option Src := readC [] l

theorem read_eq (t : String) : read t = readL t.toList := by
  simp [read, readAt, codes, readC]

theorem readAt_ofList {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (h : codes vs = some cs)
    (l : List Char) : readAt vs (String.ofList l) = readC cs l := by
  simp [readAt, readC, h, String.toList_ofList]

/-- The text or, for `m`, its doubled text. -/
def Src.up (m : Bool) (s : Src) : Src := if m then s.dbl else s

/-- The scalar of the text or of its doubled text. -/
noncomputable def Src.upt (m : Bool) (s : Src) : ℂ :=
  if m then s.tot * (starRingEnd ℂ) s.tot else s.tot

/-- The text `t`, with discards if `g`, is read at `vs`, doubled if `m`, as `D` over `E` with the
scalar `s` and `o` outputs. -/
def SideAt (vs : List (String × ℕ)) (m g : Bool) (o : ℕ) (t : String) (E : Env) (s : ℂ)
    (D : Diagram) : Prop :=
  ∃ S x, readAt vs t = some S ∧ S.Once ∧ S.good ∧ S.mixed = g ∧ S.meant m = some x ∧
    Placed x ∧ x.outs.length = o ∧ x.bdims.map S.env.dimv = D.bdims.map E.dimv ∧ S.upt m = s ∧
    ∀ σ, D.InRange E σ → x.eval S.env σ = D.eval E σ

/-- `SideAt` of a text that leaves no name open. -/
abbrev Side : Bool → Bool → ℕ → String → Env → ℂ → Diagram → Prop := SideAt []

theorem uses_of {vs : List (String × ℕ)} {L R : String} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true) :
    ∀ v ∈ vs, (usesIn L v.1 || usesIn R v.1) = true := fun v hv =>
  List.all_eq_true.1 hu v.1 (hn ▸ List.mem_map_of_mem hv)

/-- The names used, from the characters of the texts. -/
theorem uses_chars {L R : String} {l r : List Char} {ns : List String} {cs : List ℕ}
    (hL : L = String.ofList l) (hR : R = String.ofList r)
    (hc : ns.map (fun n => code n.toList) = cs)
    (h : (cs.all fun c => used ((lines (lex l 0 0 0)).flatMap names) c ||
      used ((lines (lex r 0 0 0)).flatMap names) c) = true) :
    ns.all (fun n => usesIn L n || usesIn R n) = true := by
  subst hL hR hc
  simpa [usesIn, String.toList_ofList, List.all_map, Function.comp_def] using h

theorem compare_of {P : Prop → Prop} {vs : List (String × ℕ)} {L R : String} {m g g' : Bool} {o : ℕ}
    {E : Env} {t t' : ℂ} {D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (hm : m = (g || g')) (a : SideAt vs m g o L E t D) (b : SideAt vs m g' o R E t' D')
    (h : P (D.bdims.map E.dimv = D'.bdims.map E.dimv ∧
      ∀ σ, D.InRange E σ → t * D.eval E σ = t' * D'.eval E σ)) : Compare P vs L R := by
  obtain ⟨A, x, a1, a2, a3, a4, a5, a0, a6, a7, a8, a9⟩ := a
  obtain ⟨B, y, b1, b2, b3, b4, b5, b0, b6, b7, b8, b9⟩ := b
  unfold Compare
  refine ⟨uses_of hn hu, A, B, a1, b1, a2, b2, a3, b3, ?_⟩
  simp only [a4, b4, ← hm]
  refine ⟨x, y, a5, b5, a0, b0, ?_⟩
  have ea : (if m then A.tot * (starRingEnd ℂ) A.tot else A.tot) = t := a8
  have eb : (if m then B.tot * (starRingEnd ℂ) B.tot else B.tot) = t' := b8
  rw [ea, eb, a6, b6, a7, b7]
  refine (congrArg P (propext ?_)).mp h
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨rfl, h1, fun σ hσ => ?_⟩
    have hD := (inRange_iff a7 σ).1 hσ
    rw [a9 σ hD, b9 σ ((inRange_iff h1 σ).1 hD), h2 σ hD]
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, fun σ hD => ?_⟩
    have := h2 σ ((inRange_iff a7 σ).2 hD)
    rwa [a9 σ hD, b9 σ ((inRange_iff h1 σ).1 hD)] at this

theorem sameAt_of {vs : List (String × ℕ)} {L R : String} {m g g' : Bool} {o : ℕ} {E : Env}
    {s s' t t' c : ℂ} {D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (h : DEqual E s D s' D') (hm : m = (g || g'))
    (a : SideAt vs m g o L E t D) (b : SideAt vs m g' o R E t' D')
    (h1 : t = c * s) (h2 : t' = c * s') : SameAt vs L R :=
  compare_of (P := fun p => p) hn hu hm a b ⟨by rw [h.1], fun σ hσ => by
    rw [h1, h2, mul_assoc, mul_assoc, h.2 σ hσ]⟩

theorem same_of {L R : String} {m g g' : Bool} {o : ℕ} {E : Env} {s s' t t' c : ℂ} {D D' : Diagram}
    (h : DEqual E s D s' D') (hm : m = (g || g')) (a : Side m g o L E t D) (b : Side m g' o R E t' D')
    (h1 : t = c * s) (h2 : t' = c * s') : Same L R := sameAt_of (ns := []) rfl rfl h hm a b h1 h2

/-- Two texts whose diagrams, on the same boundary, are not equal. -/
theorem differAt_of {vs : List (String × ℕ)} {L R : String} {m g g' : Bool} {o : ℕ} {E : Env}
    {s s' t t' c : ℂ} {D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (h : ¬ DEqual E s D s' D') (hb : D.bdims = D'.bdims)
    (hm : m = (g || g')) (a : SideAt vs m g o L E t D) (b : SideAt vs m g' o R E t' D')
    (h0 : c ≠ 0) (h1 : t = c * s) (h2 : t' = c * s') : DifferAt vs L R :=
  compare_of (P := Not) hn hu hm a b fun ⟨_, H⟩ => h ⟨hb, fun σ hσ => by
    have := H σ hσ
    rw [h1, h2, mul_assoc, mul_assoc] at this
    exact mul_left_cancel₀ h0 this⟩

/-- Two texts with different numbers of outputs or different boundary dimensions. -/
theorem differAt_of_size {vs : List (String × ℕ)} {L R : String} {m g g' : Bool} {o o' : ℕ}
    {E : Env} {t t' : ℂ} {D D' : Diagram} {ns : List String}
    (hn : vs.map (·.1) = ns) (hu : ns.all (fun n => usesIn L n || usesIn R n) = true)
    (hm : m = (g || g')) (a : SideAt vs m g o L E t D)
    (b : SideAt vs m g' o' R E t' D') (h : o ≠ o' ∨ D.bdims.map E.dimv ≠ D'.bdims.map E.dimv) :
    DifferAt vs L R := by
  obtain ⟨S, x, a1, a2, a3, a4, a5, a0, a6, a7, a8, -⟩ := a
  obtain ⟨S', y, b1, b2, b3, b4, b5, b0, b6, b7, b8, -⟩ := b
  subst hm a4 b4
  refine ⟨uses_of hn hu, S, S', a1, b1, a2, b2, a3, b3, x, y, a5, b5, a0, b0, fun ⟨h1, h2, _⟩ => ?_⟩
  rw [a6, b6] at h1
  rw [a7, b7] at h2
  exact h.elim (· h1) (· h2)

theorem not_sameAt {vs : List (String × ℕ)} {L R : String} (h : DifferAt vs L R) :
    ¬ SameAt vs L R := by
  rintro ⟨-, a, b, a1, b1, -, -, -, -, x, y, x1, y1, -, -, H⟩
  obtain ⟨-, a', b', a1', b1', -, -, -, -, x', y', x1', y1', -, -, H'⟩ := h
  obtain rfl := Option.some.inj (a1.symm.trans a1')
  obtain rfl := Option.some.inj (b1.symm.trans b1')
  obtain rfl := Option.some.inj (x1.symm.trans x1')
  obtain rfl := Option.some.inj (y1.symm.trans y1')
  exact H' H

/-- The copy scalars with their counts. -/
def Src.eachC (s : Src) : List (Ex × ℕ) :=
  s.each.map fun e => (e.2, ((s.boxes.find? (·.id = e.1)).map (·.mult)).getD 0)

/-- The scalar of scalars `sc` and copy scalars `ec`. -/
noncomputable def totL (sc : List Ex) (ec : List (Ex × ℕ)) : ℂ :=
  (sc.map (·.val fun _ => 0)).prod * (ec.map fun e => (e.1.val fun _ => 0) ^ e.2).prod

/-- A phase class: whether it is weights, entries, variant, and the diagram's dimension and phase
index. -/
abbrev PhC := Bool × List (Tok × Ex) × ℕ × ℕ × ℕ

/-- The dimension of the node whose phase index is `a` or a variant of it. -/
def Src.dimOf (s : Src) (a : ℕ) : ℕ :=
  (s.dims.lookup (a / 4)).getD 1

/-- The phase index `a` of the text and `b` of the diagram on dimension `d` make a class of `PL`. -/
def phbL (PL : List PhC) (dv : ℕ → ℕ) (S : Src) (w : Bool) (d a b : ℕ) : Bool :=
  decide ((w, (S.phases.lookup (a / 4)).getD [], a % 4, d, b) ∈ PL) &&
    (decide (a % 4 < 2) || Nat.beq (S.dimOf a) (dv d) ||
      ((S.phases.lookup (a / 4)).getD []).isEmpty)

/-- What a class says. -/
def PhC.OK (E : Env) : PhC → Prop
  | (false, es, v, d, b) => ∀ k < E.dimv d, ex (phv es v (E.dimv d) k) = ex (E.phase b k)
  | (true, es, v, d, b) => ∀ k < E.dimv d, (if v = 0 then weightAt es k
      else (starRingEnd ℂ) (weightAt es k)) = E.coef b k

/-- A phase class read off rational phases `q`. -/
theorem PhC.ok_of {E : Env} {es : List (Tok × Ex)} {v d b D : ℕ} (q : ℕ → ℕ → ℚ) (hD : E.dimv d = D)
    (hq : ∀ k, E.phase b k = (q b k : ℝ)) (h : phvT es v D (q b) = true) :
    PhC.OK E (false, es, v, d, b) := by
  intro k hk
  rw [hq, hD]
  exact phvT_ok h k (hD ▸ hk)

/-- The entry `e` is `a / c` up to whole turns; for a fraction by whole numbers. -/
def lvl (c a : ℕ) (f : ℕ → ℕ) : Ex → Bool
  | .div (.num p) (.num m) => Nat.blt 0 m && Nat.beq (c * p % (c * m)) (a * m % (c * m))
  | e => match e.rat f with
    | some t => decide ((t - (a : ℚ) / (c : ℚ)).den = 1)
    | none => false

theorem lvl_ok {c a : ℕ} (hc : 0 < c) {f : ℕ → ℕ} {e : Ex} (h : lvl c a f e = true) :
    ∃ t, e.rat f = some t ∧ (t - (a : ℚ) / (c : ℚ)).den = 1 := by
  unfold lvl at h
  split at h
  · next p m =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hm, h⟩ := h
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd (n := c * m)).1 h
    have h2 : (a : ℚ) * m - c * p = c * m * k := by exact_mod_cast hk
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    refine ⟨(p : ℚ) / m, by simp [Ex.rat], ?_⟩
    have h3 : (p : ℚ) / m - (a : ℚ) / c = ((-k : ℤ) : ℚ) := by
      push_cast
      rw [div_sub_div _ _ hm' hc', div_eq_iff (mul_ne_zero hm' hc')]
      linarith
    rw [h3]
    exact Rat.den_intCast _
  · split at h
    · next t ht => exact ⟨t, ht, of_decide_eq_true h⟩
    · exact absurd h Bool.false_ne_true

theorem den_mod {a c : ℕ} (hc : 0 < c) (h : Nat.beq (a % c) 0 = true) : ((a : ℚ) / (c : ℚ)).den = 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hc']
  exact Rat.den_natCast _

/-- `pass` for the phases `l / c`, the list read once. -/
def passL (c : ℕ) : ℕ → ℕ → List ℕ → List (Tok × Ex) → Bool
  | 0, _, _, _ => true
  | n + 1, j, l, [] => Nat.beq (l.headD 0 % c) 0 && passL c n (j + 1) l.tail []
  | n + 1, j, l, (.w x s m, e) :: es =>
    if Nat.beq m j then lvl c (l.headD 0) (fun y => if y = x then j else 0) e && passL c n (j + 1) l.tail es
    else Nat.beq (l.headD 0 % c) 0 && passL c n (j + 1) l.tail ((.w x s m, e) :: es)
  | _ + 1, _, _, (.p _, _) :: _ => false

theorem passL_ok {c : ℕ} (hc : 0 < c) {q : ℕ → ℚ} {k : List ℕ}
    (hq : ∀ i, q i = ((k.getD i 0 : ℕ) : ℚ) / (c : ℚ)) :
    ∀ (n j : ℕ) (l : List ℕ) (es : List (Tok × Ex)), (∀ i, l.getD i 0 = k.getD (j + i) 0) →
      passL c n j l es = true → pass q n j es = true
  | 0, _, _, _, _, _ => by simp [pass]
  | n + 1, j, l, es, hl, h => by
    have h0 : q j = ((l.headD 0 : ℕ) : ℚ) / (c : ℚ) := by
      rw [hq, ← Nat.add_zero j, ← hl 0]
      cases l <;> rfl
    have ht : ∀ i, l.tail.getD i 0 = k.getD (j + 1 + i) 0 := fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, ← hl (i + 1)]
      cases l <;> rfl
    match es, h with
    | [], h =>
      simp only [passL, Bool.and_eq_true] at h
      simp only [pass, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0 ▸ den_mod hc h.1, passL_ok hc hq n _ _ _ ht h.2⟩
    | (.w x s m, e) :: es, h =>
      unfold passL at h
      unfold pass
      split at h
      · next hm =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨t, h1, h2⟩ := lvl_ok hc h.1
        rw [ite_eq_left hm, h1]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0 ▸ h2, passL_ok hc hq n _ _ _ ht h.2⟩
      · next hm =>
        simp only [Bool.and_eq_true] at h
        rw [ite_eq_right hm]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0 ▸ den_mod hc h.1, passL_ok hc hq n _ _ _ ht h.2⟩
    | (.p _, _) :: _, h => exact absurd h (by simp [passL])

/-- A phase class without a phase, at any dimension. -/
theorem PhC.ok_zero {E : Env} {es : List (Tok × Ex)} {v d b : ℕ} (he : es = [])
    (h : ∀ k, E.phase b k = 0) : PhC.OK E (false, es, v, d, b) := by
  intro k _
  rw [h, he]
  simp [phv, phaseAt, at_]

/-- A phase class read off a list of whole numbers over `c`. -/
theorem PhC.ok_list {E : Env} {es : List (Tok × Ex)} {d b D : ℕ} (l : List ℕ) (c : ℕ) (hD : E.dimv d = D)
    (hq : ∀ k, E.phase b k = ((l.getD k 0 : ℕ) : ℝ) / ((c : ℕ) : ℝ))
    (h : (Nat.blt 0 c && rising 0 es && passL c D 0 l es) = true) : PhC.OK E (false, es, 0, d, b) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hc, hr⟩, h⟩ := h
  refine PhC.ok_of (fun _ k => ((l.getD k 0 : ℕ) : ℚ) / (c : ℚ)) hD (fun k => ?_) ?_
  · rw [hq]
    push_cast
    rfl
  · unfold phvT
    rw [if_pos (by simp [hr])]
    exact passL_ok hc (fun _ => rfl) D 0 l es (fun i => by rw [Nat.zero_add]) h

theorem phbL_ok {PL : List PhC} {E : Env} {S : Src} (h : ∀ p ∈ PL, p.OK E) :
    PhbOK S.env E (phbL PL E.dimv S) := by
  refine ⟨fun d a b hb k hk => ?_, fun d a b hb k hk => ?_⟩ <;>
    simp only [phbL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq] at hb <;>
    obtain ⟨hm, hd⟩ := hb
  · rw [← h _ hm k hk]
    congr 1
    show (if a % 4 = 0 then _ else if a % 4 = 1 then _ else _) = _
    unfold phv
    split_ifs with h3 h4
    · rfl
    · rfl
    · rcases hd with (h5 | h5) | h5
      · omega
      · simp only [← h5]
        rfl
      · have h6 : ∀ j, phaseAt ((S.phases.lookup (a / 4)).getD []) j = 0 := fun j => by
          rw [List.isEmpty_iff.1 h5]
          simp [phaseAt, at_]
        simp only [h6]
  · exact h _ hm k hk

theorem env_dimv (S : Src) (x : ℕ) (h : 0 < x) : S.env.dimv x = x := if_neg (by omega)

/-- Every leg once, by the kernel. -/
def Src.onceb (s : Src) : Bool :=
  (s.outs ++ s.ins ++ s.wires.flatMap fun w => [w.1, w.2]).isPerm
    (s.nodes.flatMap fun n => legsOn true n ++ legsOn false n)

/-- `Src.good`, by the kernel. -/
def Src.goodb (s : Src) : Bool :=
  (s.wires.all fun w => Nat.beq (s.dia.portDim w.1) (s.dia.portDim w.2)) && s.outs.all (·.out) &&
    s.ins.all (!·.out) && s.fit

theorem good_ok {S : Src} (h : S.goodb = true) : S.good := by
  simp only [Src.goodb, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  exact ⟨fun w hw => by rw [h.1.1.1 w hw], h.1.1.2, h.1.2, h.2⟩

/-- What the text's own part must be: phases, scalars, discards, copy scalars. -/
def ownB (ph : List (ℕ × List (Tok × Ex))) (sc : List Ex) (ec : List (Ex × ℕ)) (g : Bool) (S : Src) :
    Bool :=
  decide (S.phases = ph) && decide (S.scalar = sc) && decide (S.eachC = ec) && S.mixed == g &&
    S.goodb

/-- A plain text against a diagram without boxes. -/
noncomputable def chkP (T : Tab) (dv : ℕ → ℕ) (PL : List PhC) (sc : List Ex) (ec : List (Ex × ℕ))
    (m g : Bool) (D : Diagram) (o : Option Src) : Bool :=
  Option.rec false (fun S => andK (ownB S.phases sc ec g S) (andK S.onceb
    (andK (decide ((S.up m).boxes = [])) (chk T dv (phbL PL dv S) (S.up m).dia D)))) o

theorem own_ok {ph : List (ℕ × List (Tok × Ex))} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {S : Src} (h : ownB ph sc ec g S = true) : S.good ∧ S.mixed = g ∧
      S.upt m = if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec := by
  simp only [ownB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, h4⟩, h5⟩ := h
  refine ⟨good_ok h5, h4, ?_⟩
  have : S.tot = totL S.scalar S.eachC := by simp [Src.tot, totL, Src.eachC, Function.comp_def]
  simp [Src.upt, this]

/-- A check of a text, from the same check of what the text says. -/
theorem chk_of {f : Option Src → Bool} {r : Option Src} {S : Src} (h : r = some S)
    (k : f (some S) = true) : f r = true := by rw [h]; exact k

theorem once_ok {S : Src} (h : S.onceb = true) : S.Once := List.isPerm_iff.1 h

theorem sideW_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {t : String} {l : List Char}
    (hw : Wired D) (hdim : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkP T E.dimv PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D := by
  subst ht
  cases hr : readC cs l with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some S =>
    rw [hr] at h
    have h' : andK (ownB S.phases sc ec g S) (andK S.onceb
      (andK (decide ((S.up m).boxes = [])) (chk T E.dimv (phbL PL E.dimv S) (S.up m).dia D))) = true := h
    simp only [andK_eq, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    obtain ⟨o1, o2, o3⟩ := own_ok (m := m) h1
    have M := matches_of_chk' hw rfl (env_dimv S) (phbL_ok hp) h4
    refine ⟨S, (S.up m).dia, by rw [readAt_ofList hv, hr], once_ok h2, o1, o2,
      (by cases m; exacts [if_pos h3, if_pos h3]), M.placed,
      by rw [M.outs, List.length_map], ?_, o3.trans hs, fun σ _ => ?_⟩
    · unfold Diagram.bdims
      rw [M.bnd, List.map_map, List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => M.portDim (List.mem_append_left _ hp)
    · exact M.eval hdim σ

theorem sideP_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {T : Tab} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {L : List (ℕ × ℕ)} {off : ℕ} {t : String} {l : List Char}
    (hc : D.check L off = true) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkP T E.dimv PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g D.outs.length t E s D := by
  have hw : Wired D := by
    cases hr : readC cs l with
    | none => rw [hr] at h; exact absurd h Bool.false_ne_true
    | some S =>
      rw [hr] at h
      have h' : andK (ownB S.phases sc ec g S) (andK S.onceb
        (andK (decide ((S.up m).boxes = [])) (chk T E.dimv (phbL PL E.dimv S) (S.up m).dia D))) = true := h
      simp only [andK_eq, Bool.and_eq_true] at h'
      exact (matches_of_chk hc rfl (env_dimv S) (phbL_ok hp) h'.2.2.2).wired
  refine sideW_ok hv hw (fun w hw => ?_) hp hs ht h
  simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.2 w hw

theorem expandK_outs {D : Diagram} (hW : WF D) (ks : ℕ → ℕ) :
    (D.expandK ks).outs.length = (D.expand ks).outs.length := by
  have h := (Diagram.L_perm hW ks).length_eq
  simp only [Diagram.bnd, List.length_append] at h
  simp only [Diagram.expandK, List.length_take]
  exact min_eq_left (by simp only [Diagram.bnd]; omega)

/-- `Rel`, computed: `c` counts the legs of `D`. -/
noncomputable def relB (c : ℕ) (E : Env) (phb : Bool → ℕ → ℕ → ℕ → Bool) (X D : Diagram) : Bool :=
  andK (goN id E.dimv phb X.nodes D.nodes 0 0 c)
    (decide (X.outs = D.outs) && decide (X.ins = D.ins) &&
      X.wires.all (fun w => D.wires.contains w || D.wires.contains (w.2, w.1)) &&
      D.wires.all (fun w => X.wires.contains w || X.wires.contains (w.2, w.1)) &&
      decide (X.wires.length = D.wires.length) && decide (X.boxes = D.boxes.map (nb E.mult)) &&
      X.wires.all fun w => Nat.beq (X.portDim w.1) (X.portDim w.2))

theorem relB_ok {c : ℕ} {E' E : Env} {phb : Bool → ℕ → ℕ → ℕ → Bool} {X D : Diagram}
    (hg : ∀ x, 0 < x → E'.dimv x = x) (hp : PhbOK E' E phb) (h : relB c E phb X D = true) :
    Rel E' E X (numb E.mult D) ∧ ∀ w ∈ X.wires, X.portDim w.1 = X.portDim w.2 := by
  simp only [relB, andK_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Nat.beq_eq] at h
  obtain ⟨h1, ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨(goN_ok rfl hg hp _ _ _ _ _ h1).all, h2, h3, h4, h5, h6, h7⟩, h8⟩

/-- A text with `repeat` boxes against a boxed diagram. -/
noncomputable def chkB (c o : ℕ) (E : Env) (PL : List PhC) (sc : List Ex) (ec : List (Ex × ℕ))
    (m g : Bool) (D : Diagram) (r : Option Src) : Bool :=
  Option.rec false (fun S => andK (ownB S.phases sc ec g S) (andK S.onceb
    (andK (decide (m = false ∧ (S.up m).boxes ≠ [] ∧ (S.up m).links = []))
      (andK (Nat.beq ((S.up m).dia.expand id).outs.length o)
        (relB c E (phbL PL E.dimv S) (S.up m).dia D))))) r

theorem sideB_ok {vs : List (String × ℕ)} {cs : List (ℕ × ℕ)} (hv : codes vs = some cs)
    {c o : ℕ} {PL : List PhC} {sc : List Ex} {ec : List (Ex × ℕ)} {m g : Bool}
    {D : Diagram} {E : Env} {s : ℂ} {t : String} {l : List Char}
    (hW : WF D) (hp : ∀ p ∈ PL, p.OK E)
    (hs : (if m then totL sc ec * (starRingEnd ℂ) (totL sc ec) else totL sc ec) = s)
    (ht : t = String.ofList l) (h : chkB c o E PL sc ec m g D (readC cs l) = true) :
    SideAt vs m g o t E s (D.expandK E.mult) := by
  subst ht
  cases hr : readC cs l with
  | none => rw [hr] at h; exact absurd h Bool.false_ne_true
  | some S =>
    rw [hr] at h
    have h' : andK (ownB S.phases sc ec g S) (andK S.onceb
      (andK (decide (m = false ∧ (S.up m).boxes ≠ [] ∧ (S.up m).links = []))
      (andK (Nat.beq ((S.up m).dia.expand id).outs.length o)
        (relB c E (phbL PL E.dimv S) (S.up m).dia D)))) = true := h
    simp only [andK_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h'
    obtain ⟨h1, h2, ⟨hm, h3, h3'⟩, h5, h4⟩ := h'
    subst hm
    obtain ⟨o1, o2, o3⟩ := own_ok (m := false) h1
    obtain ⟨R, hd⟩ := relB_ok (env_dimv S) (phbL_ok hp) h4
    obtain ⟨hb, he⟩ := expandK_rel R hW hd rfl
    refine ⟨S, _, by rw [readAt_ofList hv, hr], once_ok h2, o1, o2, (if_neg h3).trans (if_pos h3'),
      placed_of (Diagram.good_expandK (Rel.wf R (WF_numb E.mult D hW) hd) id), ?_, hb, o3.trans hs, he⟩
    rw [← h5]
    exact expandK_outs (Rel.wf R (WF_numb E.mult D hW) hd) id

/-! ## Scalars -/

theorem half_pow (n k : ℕ) :
    (n : ℂ) ^ ((k : ℂ) / (2 : ℕ)) = (n : ℂ) ^ (k / 2) * rt n ^ (k % 2) := by
  have h : (n : ℂ) ^ ((k : ℂ) / (2 : ℕ)) = rt n ^ k := by
    unfold rt
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : rt n ^ 2 = (n : ℂ) := by
    unfold rt
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp
  rw [h]
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, h2]

theorem half_one (n : ℕ) : (n : ℂ) ^ (1 / 2 : ℂ) = rt n := by
  have := half_pow n 1
  simpa using this

theorem rtPow {n k : ℕ} (h : 2 ≤ k) : rt n ^ k = (n : ℂ) ^ (k / 2) * rt n ^ (k % 2) := by
  have h2 : rt n ^ 2 = (n : ℂ) := by
    unfold rt
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, h2]

theorem rtInv (n : ℕ) : (rt n)⁻¹ = rt n * (n : ℂ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [rt]
  · have h2 := rtPow (n := n) (k := 2) le_rfl
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have h1 : rt n ≠ 0 := fun e => h0 (by simpa [e] using h2.symm)
    field_simp
    simpa using h2.symm

theorem conjRt (n : ℕ) : (starRingEnd ℂ) (rt n) = rt n := Complex.conj_ofReal _

theorem half_lit (n k : ℕ) [n.AtLeastTwo] [k.AtLeastTwo] :
    (ofNat(n) : ℂ) ^ ((ofNat(k) : ℂ) / 2) = (n : ℂ) ^ (k / 2) * rt n ^ (k % 2) := by
  have := half_pow n k
  rw [Nat.cast_ofNat] at this
  exact this

theorem half_lit1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℂ) ^ (1 / 2 : ℂ) = rt n := half_one n

theorem half_lit2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℂ) ^ (2⁻¹ : ℂ) = rt n := by
  have := half_one n
  rw [one_div] at this
  exact this

theorem sqrt_lit (n : ℕ) [n.AtLeastTwo] : ((√(ofNat(n) : ℝ) : ℝ) : ℂ) = rt n := rfl

theorem om_cos (n k : ℕ) (t : ℝ) (h : 2 * Real.pi * k / n = t) :
    om n ^ k = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [om, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← h]
  congr 1
  push_cast
  ring

theorem rt_two : (rt 2 : ℂ) = ((√2 : ℝ) : ℂ) := by simp [rt]

theorem rt_three : (rt 3 : ℂ) = ((√3 : ℝ) : ℂ) := by simp [rt]

/-- Evaluates a root of unity at the angle `t`. -/
macro "root_at " t:term : tactic => `(tactic| (
  rw [om_cos _ _ $t (by push_cast; ring)]
  simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, rt_two, rt_three]
  push_cast
  ring))

theorem om_8_1 : om 8 = rt 2 / 2 + rt 2 / 2 * Complex.I := by
  rw [← pow_one (om 8)]
  root_at (Real.pi / 4)

theorem om_8_2 : om 8 ^ 2 = Complex.I := by
  root_at (Real.pi / 2)

theorem om_8_3 : om 8 ^ 3 = -(rt 2 / 2) + rt 2 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 4)

theorem om_8_4 : om 8 ^ 4 = -1 := by
  root_at (Real.pi)

theorem om_8_5 : om 8 ^ 5 = -(rt 2 / 2) - rt 2 / 2 * Complex.I := by
  root_at (Real.pi / 4 + Real.pi)

theorem om_8_6 : om 8 ^ 6 = -Complex.I := by
  root_at (Real.pi / 2 + Real.pi)

theorem om_8_7 : om 8 ^ 7 = rt 2 / 2 - rt 2 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 4)

theorem om_24_2 : om 24 ^ 2 = rt 3 / 2 + 1 / 2 * Complex.I := by
  root_at (Real.pi / 6)

theorem om_24_4 : om 24 ^ 4 = 1 / 2 + rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3)

theorem om_24_6 : om 24 ^ 6 = Complex.I := by
  root_at (Real.pi / 2)

theorem om_24_8 : om 24 ^ 8 = -1 / 2 + rt 3 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 3)

theorem om_24_10 : om 24 ^ 10 = -(rt 3 / 2) + 1 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 6)

theorem om_24_12 : om 24 ^ 12 = -1 := by
  root_at (Real.pi)

theorem om_24_14 : om 24 ^ 14 = -(rt 3 / 2) - 1 / 2 * Complex.I := by
  root_at (Real.pi / 6 + Real.pi)

theorem om_24_16 : om 24 ^ 16 = -1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3 + Real.pi)

theorem om_24_18 : om 24 ^ 18 = -Complex.I := by
  root_at (Real.pi / 2 + Real.pi)

theorem om_24_20 : om 24 ^ 20 = 1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 3)

theorem om_24_22 : om 24 ^ 22 = rt 3 / 2 - 1 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 6)

theorem om_24_3 : om 24 ^ 3 = rt 2 / 2 + rt 2 / 2 * Complex.I := by
  root_at (Real.pi / 4)

theorem om_24_9 : om 24 ^ 9 = -(rt 2 / 2) + rt 2 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 4)

theorem om_24_15 : om 24 ^ 15 = -(rt 2 / 2) - rt 2 / 2 * Complex.I := by
  root_at (Real.pi / 4 + Real.pi)

theorem om_24_21 : om 24 ^ 21 = rt 2 / 2 - rt 2 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 4)

theorem ex_quarter : ex (1 / 4) = Complex.I := by
  rw [← om_8_2, om, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ex_half : ex (1 / 2) = -1 := by
  rw [← om_8_4, om, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ex_three_quarters : ex (3 / 4) = -Complex.I := by
  rw [← om_8_6, om, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rt_mul_sq (a b n : ℕ) (h : n = a ^ 2 * b) : rt n = a * rt b := by
  subst h
  simp [rt]

theorem rt_8 : rt 8 = 2 * rt 2 := by simpa using rt_mul_sq 2 2 8 rfl

theorem rt_12 : rt 12 = 2 * rt 3 := by simpa using rt_mul_sq 2 3 12 rfl

theorem rt_18 : rt 18 = 3 * rt 2 := by simpa using rt_mul_sq 3 2 18 rfl

theorem rt_32 : rt 32 = 4 * rt 2 := by simpa using rt_mul_sq 4 2 32 rfl

theorem ex_none : ex 0 = 1 := by simp [ex]

theorem om_2_1 : om 2 = -1 := by
  rw [← pow_one (om 2)]
  root_at (Real.pi)

theorem om_3_1 : om 3 = -1 / 2 + rt 3 / 2 * Complex.I := by
  rw [← pow_one (om 3)]
  root_at (Real.pi - Real.pi / 3)

theorem om_3_2 : om 3 ^ 2 = -1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3 + Real.pi)

theorem om_4_1 : om 4 = Complex.I := by
  rw [← pow_one (om 4)]
  root_at (Real.pi / 2)

theorem om_4_2 : om 4 ^ 2 = -1 := by
  root_at (Real.pi)

theorem om_4_3 : om 4 ^ 3 = -Complex.I := by
  root_at (Real.pi / 2 + Real.pi)

theorem om_6_1 : om 6 = 1 / 2 + rt 3 / 2 * Complex.I := by
  rw [← pow_one (om 6)]
  root_at (Real.pi / 3)

theorem om_6_2 : om 6 ^ 2 = -1 / 2 + rt 3 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 3)

theorem om_6_3 : om 6 ^ 3 = -1 := by
  root_at (Real.pi)

theorem om_6_4 : om 6 ^ 4 = -1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3 + Real.pi)

theorem om_6_5 : om 6 ^ 5 = 1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 3)

theorem om_12_1 : om 12 = rt 3 / 2 + 1 / 2 * Complex.I := by
  rw [← pow_one (om 12)]
  root_at (Real.pi / 6)

theorem om_12_2 : om 12 ^ 2 = 1 / 2 + rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3)

theorem om_12_3 : om 12 ^ 3 = Complex.I := by
  root_at (Real.pi / 2)

theorem om_12_4 : om 12 ^ 4 = -1 / 2 + rt 3 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 3)

theorem om_12_5 : om 12 ^ 5 = -(rt 3 / 2) + 1 / 2 * Complex.I := by
  root_at (Real.pi - Real.pi / 6)

theorem om_12_6 : om 12 ^ 6 = -1 := by
  root_at (Real.pi)

theorem om_12_7 : om 12 ^ 7 = -(rt 3 / 2) - 1 / 2 * Complex.I := by
  root_at (Real.pi / 6 + Real.pi)

theorem om_12_8 : om 12 ^ 8 = -1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (Real.pi / 3 + Real.pi)

theorem om_12_9 : om 12 ^ 9 = -Complex.I := by
  root_at (Real.pi / 2 + Real.pi)

theorem om_12_10 : om 12 ^ 10 = 1 / 2 - rt 3 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 3)

theorem om_12_11 : om 12 ^ 11 = rt 3 / 2 - 1 / 2 * Complex.I := by
  root_at (2 * Real.pi - Real.pi / 6)

theorem mul_exp_exp (a x y : ℂ) :
    a * Complex.exp x * Complex.exp y = a * Complex.exp (x + y) := by rw [mul_assoc, Complex.exp_add]

theorem exp_pi (n k : ℕ) (x : ℂ) (h : 2 * k / n = x) :
    Complex.exp (Real.pi * Complex.I * x) = om n ^ k := by
  rw [om, ← Complex.exp_nat_mul, ← h]
  congr 1
  ring

theorem exp_pi_neg (n k : ℕ) (x : ℂ) (h : 2 * k / n = -x) :
    Complex.exp (Real.pi * Complex.I * x) = (om n ^ k)⁻¹ := by
  rw [← exp_pi n k (-x) h, ← Complex.exp_neg]
  congr 1
  ring

theorem exp_q1a : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 4)) = rt 2 / 2 + rt 2 / 2 * Complex.I := by
  rw [exp_pi 8 1 _ (by norm_num), pow_one, om_8_1]

theorem exp_q1b : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 / 4)) = rt 2 / 2 + rt 2 / 2 * Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi 8 1 _ (by norm_num), pow_one, om_8_1]

theorem exp_q2a : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2)) = Complex.I := by
  rw [exp_pi 8 2 _ (by norm_num), om_8_2]

theorem exp_q2b : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 / 2)) = Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi 8 2 _ (by norm_num), om_8_2]

theorem exp_q3a : Complex.exp ((Real.pi : ℂ) * Complex.I * (3 / 4)) = -(rt 2 / 2) + rt 2 / 2 * Complex.I := by
  rw [exp_pi 8 3 _ (by norm_num), om_8_3]

theorem exp_q3b : Complex.exp (Complex.I * (Real.pi : ℂ) * (3 / 4)) = -(rt 2 / 2) + rt 2 / 2 * Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi 8 3 _ (by norm_num), om_8_3]

theorem exp_m1a : Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / 4)) = rt 2 / 2 - rt 2 / 2 * Complex.I := by
  rw [exp_pi_neg 8 1 _ (by norm_num), pow_one, om_8_1]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

theorem exp_m1b : Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 / 4)) = rt 2 / 2 - rt 2 / 2 * Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi_neg 8 1 _ (by norm_num), pow_one, om_8_1]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

theorem exp_m2a : Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / 2)) = -Complex.I := by
  rw [exp_pi_neg 8 2 _ (by norm_num), om_8_2]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

theorem exp_m2b : Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 / 2)) = -Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi_neg 8 2 _ (by norm_num), om_8_2]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

theorem exp_m3a : Complex.exp ((Real.pi : ℂ) * Complex.I * (-3 / 4)) = -(rt 2 / 2) - rt 2 / 2 * Complex.I := by
  rw [exp_pi_neg 8 3 _ (by norm_num), om_8_3]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

theorem exp_m3b : Complex.exp (Complex.I * (Real.pi : ℂ) * (-3 / 4)) = -(rt 2 / 2) - rt 2 / 2 * Complex.I := by
  rw [mul_comm Complex.I]
  rw [exp_pi_neg 8 3 _ (by norm_num), om_8_3]
  exact inv_eq_of_mul_eq_one_right (by
    ring_nf
    simp only [Complex.I_sq, rtPow le_rfl]
    norm_num)

/-- `om 24` at the powers prime to 24. -/
theorem om_24_24 : om 24 ^ 24 = 1 := by
  rw [show 24 = 12 * 2 from rfl, pow_mul, om_24_12]; norm_num

theorem om_24_1 : om 24 = (-(rt 2 / 2) + rt 2 / 2 * Complex.I) *
    (-1 / 2 - rt 3 / 2 * Complex.I) := by
  rw [← om_24_9, ← om_24_16]
  linear_combination (-om 24) * om_24_24

theorem om_24_5 : om 24 ^ 5 = (rt 2 / 2 - rt 2 / 2 * Complex.I) *
    (-1 / 2 + rt 3 / 2 * Complex.I) := by
  rw [← om_24_21, ← om_24_8]
  linear_combination (-om 24 ^ 5) * om_24_24

theorem om_24_7 : om 24 ^ 7 = (-(rt 2 / 2) - rt 2 / 2 * Complex.I) *
    (-1 / 2 - rt 3 / 2 * Complex.I) := by
  rw [← om_24_15, ← om_24_16]
  linear_combination (-om 24 ^ 7) * om_24_24

theorem om_24_11 : om 24 ^ 11 = (rt 2 / 2 + rt 2 / 2 * Complex.I) *
    (-1 / 2 + rt 3 / 2 * Complex.I) := by
  rw [← om_24_3, ← om_24_8]
  ring

theorem om_24_13 : om 24 ^ 13 = (rt 2 / 2 - rt 2 / 2 * Complex.I) *
    (-1 / 2 - rt 3 / 2 * Complex.I) := by
  rw [← om_24_21, ← om_24_16]
  linear_combination (-om 24 ^ 13) * om_24_24

theorem om_24_17 : om 24 ^ 17 = (-(rt 2 / 2) + rt 2 / 2 * Complex.I) *
    (-1 / 2 + rt 3 / 2 * Complex.I) := by
  rw [← om_24_9, ← om_24_8]
  ring

theorem om_24_19 : om 24 ^ 19 = (rt 2 / 2 + rt 2 / 2 * Complex.I) *
    (-1 / 2 - rt 3 / 2 * Complex.I) := by
  rw [← om_24_3, ← om_24_16]
  ring

theorem om_24_23 : om 24 ^ 23 = (-(rt 2 / 2) - rt 2 / 2 * Complex.I) *
    (-1 / 2 + rt 3 / 2 * Complex.I) := by
  rw [← om_24_15, ← om_24_8]
  ring

/-- Closes an equality of root expressions over `√2`, `√3`, `i` and exponentials. -/
macro "roots" : tactic => `(tactic| (
  try simp only [rt_8, rt_12, rt_18, rt_32, rtInv, inv_neg, inv_one, Complex.inv_I, ex_quarter,
    ex_half, ex_three_quarters, om_8_1, ↓om_8_2, ↓om_8_3, ↓om_8_4, ↓om_8_5, ↓om_8_6, ↓om_8_7,
    ↓om_24_2, ↓om_24_4, ↓om_24_6, ↓om_24_8, ↓om_24_10, ↓om_24_12, ↓om_24_14, ↓om_24_16,
    ↓om_24_18, ↓om_24_20, ↓om_24_22, ↓om_24_5, ↓om_24_7, ↓om_24_11, ↓om_24_13, ↓om_24_17,
    ↓om_24_19, ↓om_24_23, om_24_1, ↓om_24_3, ↓om_24_9, ↓om_24_15, ↓om_24_21, om_2_1, om_3_1,
    ↓om_3_2, om_4_1, ↓om_4_2, ↓om_4_3, om_6_1, ↓om_6_2, ↓om_6_3, ↓om_6_4, ↓om_6_5, om_12_1,
    ↓om_12_2, ↓om_12_3, ↓om_12_4, ↓om_12_5, ↓om_12_6, ↓om_12_7, ↓om_12_8, ↓om_12_9, ↓om_12_10,
    ↓om_12_11]
  all_goals first
    | ring1
    | (ring_nf
       try simp only [Complex.I_sq]
       try simp (discharger := norm_num) only [rtPow, inv_pow, rtInv, Nat.reduceDiv, Nat.reduceMod,
         pow_one, pow_zero, mul_one, Nat.cast_ofNat]
       all_goals ring1)
    | (simp only [om, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
       congr 1
       push_cast
       ring1)
    | (simp only [om, ← Complex.exp_nat_mul, ← Complex.exp_neg, mul_exp_exp, ← Complex.exp_add]
       ring_nf
       try simp only [Complex.exp_zero, one_mul, mul_one, exp_q1a, exp_q1b, exp_q2a, exp_q2b,
         exp_q3a, exp_q3b, exp_m1a, exp_m1b, exp_m2a, exp_m2b, exp_m3a, exp_m3b]
       all_goals try ring1
       done)))

/-- Closes the reading of a scalar. -/
macro "scal" : tactic => `(tactic| (
  simp only [totL, Ex.val, code, List.foldl, List.map, List.prod_cons, List.prod_nil, neg_div,
    Complex.cpow_neg, if_true, if_false, Bool.false_eq_true]
  first
    | done
    | (norm_num [conjRt, Complex.cpow_neg]; done)
    | (try norm_num [Complex.cpow_neg, conjRt, half_lit, half_lit1, half_lit2]
       try simp only [half_lit, half_lit1, half_lit2, Nat.reduceDiv, Nat.reduceMod, pow_one, pow_zero,
         mul_one, one_mul, conjRt, map_ofNat, map_mul, map_inv₀, map_add, map_sub, map_neg, map_div₀,
         map_pow, map_one, map_natCast, mul_inv, div_eq_mul_inv, mul_pow, inv_pow]
       try simp only [sqrt_lit]
       try simp only [rtInv]
       try push_cast
       try ring_nf
       try simp (discharger := norm_num) only [rtPow]
       try push_cast
       try norm_num
       try ring_nf
       try first
         | roots
         | (simp only [om, ← Complex.exp_nat_mul, ← Complex.exp_neg, mul_exp_exp, ← Complex.exp_add]
            push_cast
            ring_nf
            done)
         | (simp only [om, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
            congr 1
            push_cast
            ring1))))

theorem cast_div (a c : ℕ) : (a : ℝ) / (c : ℝ) = (((a : ℚ) / (c : ℚ) : ℚ) : ℝ) := by push_cast; rfl

/-- An empty row of a table over `M` reads 0. -/
theorem cast_none (M k : ℕ) : ((([] : List ℕ).getD k 0 : ℕ) : ℝ) / ((M : ℕ) : ℝ) = 0 := by simp

/-- The empty phase polynomial over `M` is 0. -/
theorem uval_none (M k : ℕ) :
    ((PSem.uval [] k + PSem.spv [] k : ℤ) : ℝ) / ((M : ℕ) : ℝ) = 0 := by
  simp [PSem.uval, PSem.spv]

/-- One entry of a phase table over the rationals and over the reals. -/
theorem ite_rat {p : Prop} [Decidable p] {a x : ℝ} {b y : ℚ} (h : a = (b : ℝ)) (g : x = (y : ℝ)) :
    (if p then a else x) = ((if p then b else y : ℚ) : ℝ) := by
  split_ifs <;> assumption

/-- Proves the phase classes, the diagram's phases being the rational `q`. -/
macro "text_phases " q:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => cast_none _ _, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => uval_none _ _, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => rfl, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_list _ _ rfl (fun _ => rfl) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_of $q rfl (fun k => ?_) (by decide +kernel), ?_⟩)
  all_goals first
    | exact (Rat.cast_zero).symm
    | exact cast_div _ _
    | (simp only [$ls,*]; push_cast; rfl)
    | (simp only [$ls,*]
       repeat refine ite_rat (by push_cast; rfl) ?_
       first
         | exact (Rat.cast_zero).symm
         | (push_cast; rfl))
    | (simp only [$ls,*]; push_cast; try split_ifs <;> push_cast <;> ring)))

/-- Proves a weight class level by level with `ls`. -/
macro "text_weight " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro k hk
  norm_num [$ls,*] at hk
  interval_cases k <;> norm_num [$ls,*, weightAt, at_, List.find?, isAt, Ex.val, code, ex_none] <;>
    first
      | done
      | (try simp only [sqrt_lit, half_lit, half_lit1, half_lit2, Nat.reduceDiv, Nat.reduceMod,
           pow_one, pow_zero, one_mul, Nat.cast_ofNat, conjRt, rtInv, map_ofNat]
         all_goals roots)))

/-- Proves the phase classes as `text_phases` and the weight classes with `ls`. -/
macro "text_weights " q:term:max " [" ps:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat' (first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => cast_none _ _, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => uval_none _ _, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_zero rfl fun _ => rfl, ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_list _ _ rfl (fun _ => rfl) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨PhC.ok_of $q rfl (fun k => ?_) (by decide +kernel), ?_⟩
    | refine List.forall_mem_cons.2 ⟨show PhC.OK _ (true, _) by text_weight [$ls,*], ?_⟩)
  all_goals first
    | exact (Rat.cast_zero).symm
    | exact cast_div _ _
    | (simp only [$ps,*]; push_cast; rfl)
    | (simp only [$ps,*]
       repeat refine ite_rat (by push_cast; rfl) ?_
       first
         | exact (Rat.cast_zero).symm
         | (push_cast; rfl))
    | (simp only [$ps,*]; push_cast; try split_ifs <;> push_cast <;> ring)))

end ArchytasZX.Read

open Lean Elab Term Meta in
/-- The characters of a text constant. -/
elab "chars% " n:ident : term => do
  let some (.defnInfo d) := (← getEnv).find? (← resolveGlobalConstNoOverload n) | throwError "no text"
  let .lit (.strVal s) := d.value | throwError "no literal"
  let ch := Lean.mkConst ``Char
  let c := mkApp (Lean.mkConst ``List.cons [0]) ch
  return s.toList.foldr (fun a r => mkApp2 c (mkApp (Lean.mkConst ``Char.ofNat) (mkRawNatLit a.toNat)) r)
    (mkApp (Lean.mkConst ``List.nil [0]) ch)

open Lean Elab Term Meta in
/-- `Eq.refl` under the binders of the goal, checked by the kernel alone, as a lemma of its own. -/
elab "krfl" : term <= ty => do
  let ty ← instantiateMVars ty
  let v ← Meta.forallTelescope ty fun xs b => do
    let some (α, _, r) := b.eq? | throwError "no equation"
    Meta.mkLambdaFVars xs (mkApp2 (Lean.mkConst ``Eq.refl [.succ (← getDecLevel α)]) α r)
  let n ← mkAuxDeclName `krfl
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })
  return Lean.mkConst n
