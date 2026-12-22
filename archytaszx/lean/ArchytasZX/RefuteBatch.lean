/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.RefuteSym
import ArchytasZX.SumSolve

/-!
# Delta steps in one batch

`sym_batch` sums out the labels of a list of delta steps at once by `sumR_solve`. Each step reads
its label's value from one node or constraint of the starting state, its legs resolved by the
earlier steps through a trie keyed by label with the step index; no state between the first and
the last is written.
-/

namespace ArchytasZX

open Finset

/-! ## Tries of labels -/

/-- `BT.look` by `Nat.beq` and `cond`. -/
def BT.lk : BT → ℕ → Option LX
  | .nil, _ => none
  | .node v l r, x =>
    bif Nat.beq x 0 then v else bif Nat.beq (x % 2) 0 then l.lk (x / 2) else r.lk (x / 2)

theorem BT.lk_eq : ∀ (t : BT) (x : ℕ), t.lk x = t.look x
  | .nil, _ => rfl
  | .node v l r, x => by
    simp only [BT.lk, BT.look, Bool.cond_eq_ite, Nat.beq_eq, BT.lk_eq l, BT.lk_eq r]

theorem toBT_lk (bs : List (ℕ × LX)) (x : ℕ) : (toBT bs).lk x = blook bs x := by
  rw [BT.lk_eq, toBT_look]

/-- The labels of a list, each with its position. -/
def tagN : ℕ → List ℕ → List (ℕ × LX)
  | _, [] => []
  | i, x :: xs => (x, .c i) :: tagN (i + 1) xs

theorem blook_tagN (x : ℕ) : ∀ (xs : List ℕ) (i : ℕ) (e : LX), blook (tagN i xs) x = some e →
    ∃ k, e = .c (i + k) ∧ xs[k]? = some x
  | [], _, _, h => by simp [tagN, blook] at h
  | y :: ys, i, e, h => by
    simp only [tagN, blook] at h
    split_ifs at h with hy
    · exact ⟨0, by simpa using h.symm, by simp [hy]⟩
    · obtain ⟨k, h1, h2⟩ := blook_tagN x ys (i + 1) e h
      exact ⟨k + 1, by rw [h1]; congr 1; omega, by simpa using h2⟩

/-- Every label of the list has its own position in the trie. -/
def posOK (T : BT) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, x :: xs => (match T.lk x with
      | some (.c k) => Nat.beq k i
      | _ => false) && posOK T (i + 1) xs

theorem posOK_get (T : BT) : ∀ (xs : List ℕ) (i k x : ℕ), posOK T i xs = true →
    xs[k]? = some x → T.lk x = some (.c (i + k))
  | [], _, _, _, _, h => by simp at h
  | y :: ys, i, k, x, h, hk => by
    simp only [posOK, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have h1 := h.1
      split at h1
      · next k hq => rw [hq, Nat.eq_of_beq_eq_true h1, Nat.add_zero]
      · exact absurd h1 Bool.false_ne_true
    | succ k =>
      rw [posOK_get T ys (i + 1) k x h.2 (by simpa using hk)]
      congr 2; omega

theorem posOK_nodup (T : BT) (xs : List ℕ) (h : posOK T 0 xs = true) : xs.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj he
  have h1 := posOK_get T xs 0 i xs[i] h (by simp)
  have h2 := posOK_get T xs 0 j xs[i] h (by rw [← he]; simp)
  rw [h1] at h2
  simp only [Option.some.injEq, LX.c.injEq] at h2
  omega

/-! ## Steps -/

/-- Where a step reads its relation, the nodes and constraints by position. -/
inductive BSrc where
  | zz : ℕ → ℕ → ℕ → BSrc
  | bs : ℕ → ℕ → BSrc
  | cn : ℕ → BSrc

/-- Steps from their labels with expressions and their sources as four numbers each. -/
def mkB : List (ℕ × LX) → List ℕ → List (ℕ × BSrc × LX)
  | (l, e) :: les, t :: a :: b :: c :: ts =>
    (l, (bif Nat.beq t 0 then .zz a b c else bif Nat.beq t 1 then .bs a b else .cn a), e) ::
      mkB les ts
  | _, _ => []

/-- The labels of the steps, each with its step index and expression. -/
def tagE : ℕ → List (ℕ × BSrc × LX) → List (ℕ × LX)
  | _, [] => []
  | i, (l, _, e) :: ds => (l, .add (.c i) e) :: tagE (i + 1) ds

theorem blook_tagE (x : ℕ) : ∀ (ds : List (ℕ × BSrc × LX)) (i : ℕ) (e : LX),
    blook (tagE i ds) x = some e → ∃ k s e', e = .add (.c (i + k)) e' ∧ ds[k]? = some (x, s, e')
  | [], _, _, h => by simp [tagE, blook] at h
  | (y, s, e') :: ds, i, e, h => by
    simp only [tagE, blook] at h
    split_ifs at h with hy
    · exact ⟨0, s, e', by simpa using h.symm, by simp [hy]⟩
    · obtain ⟨k, s, e', h1, h2⟩ := blook_tagE x ds (i + 1) e h
      exact ⟨k + 1, s, e', by rw [h1]; congr 2; omega, by simpa using h2⟩

/-- An expression with each label `x` replaced by `f x`. -/
def LX.bind (f : ℕ → LX) : LX → LX
  | .v x => f x
  | .c k => .c k
  | .add a b => .add (a.bind f) (b.bind f)
  | .mul k a => .mul k (a.bind f)
  | .div a k => .div (a.bind f) k
  | .mod a k => .mod (a.bind f) k
  | .neg a n => .neg (a.bind f) n

theorem LX.bind_eval (f : ℕ → LX) (τ ρ : ℕ → ℕ) :
    ∀ e : LX, (∀ x ∈ e.vars, (f x).eval τ = ρ x) → (e.bind f).eval τ = e.eval ρ
  | .v x, h => h x (by simp [LX.vars])
  | .c _, _ => rfl
  | .add a b, h => by
    simp only [LX.bind, LX.eval]
    rw [LX.bind_eval f τ ρ a fun x hx => h x (by simp [LX.vars, hx]),
      LX.bind_eval f τ ρ b fun x hx => h x (by simp [LX.vars, hx])]
  | .mul _ a, h => by
    simp only [LX.bind, LX.eval]
    rw [LX.bind_eval f τ ρ a fun x hx => h x (by simpa [LX.vars] using hx)]
  | .div a _, h => by
    simp only [LX.bind, LX.eval]
    rw [LX.bind_eval f τ ρ a fun x hx => h x (by simpa [LX.vars] using hx)]
  | .mod a _, h => by
    simp only [LX.bind, LX.eval]
    rw [LX.bind_eval f τ ρ a fun x hx => h x (by simpa [LX.vars] using hx)]
  | .neg a _, h => by
    simp only [LX.bind, LX.eval]
    rw [LX.bind_eval f τ ρ a fun x hx => h x (by simpa [LX.vars] using hx)]

/-- An expression resolved by the steps before `i`, `fuel` levels deep. -/
def resE (T : BT) (i : ℕ) : ℕ → LX → LX
  | 0, e => e
  | n + 1, e => e.bind fun x => match T.lk x with
      | some (.add (.c k) e') => bif Nat.blt k i then resE T i n e' else .v x
      | _ => .v x

theorem resE_eval (ds : List (ℕ × BSrc × LX)) (i : ℕ) (a : ℕ → ℕ)
    (ha : ∀ k < i, ∀ y s e, ds[k]? = some (y, s, e) → a y = e.eval a) :
    ∀ (n : ℕ) (e : LX), (resE (toBT (tagE 0 ds)) i n e).eval a = e.eval a
  | 0, _ => rfl
  | n + 1, e => by
    simp only [resE]
    apply LX.bind_eval
    intro x _
    split
    · next k e' hq =>
      rw [toBT_lk] at hq
      obtain ⟨k', s, e'', h1, h2⟩ := blook_tagE x ds 0 _ hq
      simp only [Nat.zero_add, LX.add.injEq, LX.c.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases hb : Nat.blt k i with
      | false => rfl
      | true =>
        rw [cond_true, resE_eval ds i a ha n e',
          ha k (by simpa [Nat.blt_eq] using hb) x s e' h2]
    · rfl

/-- Levels a leg is resolved to. -/
def RES_FUEL : ℕ := 4096

/-- A label's expression under the bindings `B` and the steps before `i`. -/
def legE (B T : BT) (i x : ℕ) : LX :=
  (resE T i RES_FUEL ((B.lk x).getD (.v x))).nz

/-- A node's legs bound to their expressions. -/
def legB (B T : BT) (i : ℕ) (n : Node) : List (ℕ × LX) :=
  (nlegs n).map fun x => (x, legE B T i x)

theorem texpr_map (f : ℕ → LX) (x : ℕ) : ∀ xs : List ℕ, x ∈ xs →
    texpr (xs.map fun y => (y, f y)) x = f x
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = x
    · subst hy; simp [texpr, blook]
    · have := texpr_map f x ys ((List.mem_cons.1 h).resolve_left fun e => hy e.symm)
      simpa [texpr, blook, hy] using this

/-- The element at a position. -/
def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: l, k => bif Nat.beq k 0 then some a else nth l (k - 1)

theorem nth_mem {α : Type} (a : α) : ∀ (l : List α) (k : ℕ), nth l k = some a → a ∈ l
  | [], _, h => by simp [nth] at h
  | b :: l, k, h => by
    simp only [nth] at h
    cases hk : Nat.beq k 0 with
    | true => rw [hk, cond_true, Option.some.injEq] at h; exact h ▸ List.mem_cons_self
    | false => rw [hk, cond_false] at h; exact List.mem_cons_of_mem _ (nth_mem a l _ h)

/-- The value step `i` reads for `l` from its source. -/
def readB (S : Shape) (D : ℕ → ℕ) (st : SSt) (B T V : BT) (i l : ℕ) :
    BSrc → Option LX
  | .zz p x y => match nth st.ns p with
    | some n => solve S D (legB B T i n) l (.zz n x y)
    | none => none
  | .bs p q => match nth st.ns p with
    | some n => match solve S D (legB B T i n) l (.bs n q) with
      | some e => bif e.vars.all (fun x => (V.lk x).isSome) then some (e.sdm D) else none
      | none => none
    | none => none
  | .cn p => match nth st.cs p with
    | some q => solve S D [] l (.cn (q.1, (resE T i RES_FUEL q.2).nz))
    | none => none

/-- `x` is a label of the trie `V` that no step before `i` binds. -/
def freeAt (T V : BT) (i x : ℕ) : Bool :=
  (V.lk x).isSome && match T.lk x with
    | some (.add (.c k) _) => Nat.ble i k
    | _ => true

/-- Expression equality by the constructors. -/
def LX.beq : LX → LX → Bool
  | .v x, .v y => Nat.beq x y
  | .c x, .c y => Nat.beq x y
  | .add a b, .add a1 b1 => a.beq a1 && b.beq b1
  | .mul k a, .mul l b => Nat.beq k l && a.beq b
  | .div a k, .div b l => Nat.beq k l && a.beq b
  | .mod a k, .mod b l => Nat.beq k l && a.beq b
  | .neg a k, .neg b l => Nat.beq k l && a.beq b
  | _, _ => false

theorem LX.beq_eq : ∀ a b : LX, a.beq b = true → a = b := by
  intro a
  induction a with
  | v x => intro b h; cases b <;> simp_all [LX.beq]
  | c x => intro b h; cases b <;> simp_all [LX.beq]
  | add a b iha ihb =>
    intro e h
    cases e <;> simp only [LX.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [iha _ h.1, ihb _ h.2]
  | mul k a ih =>
    intro e h
    cases e <;> simp only [LX.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, ih _ h.2]
  | div a k ih =>
    intro e h
    cases e <;> simp only [LX.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, ih _ h.2]
  | mod a k ih =>
    intro e h
    cases e <;> simp only [LX.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, ih _ h.2]
  | neg a k ih =>
    intro e h
    cases e <;> simp only [LX.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, ih _ h.2]

/-- Step `i` binds the summed label `l`, at a position below `m` of the trie `V`, to `e`. -/
def stepB (S : Shape) (D : ℕ → ℕ) (st : SSt) (B T V : BT) (m i l : ℕ)
    (s : BSrc) (e : LX) : Bool :=
  (match V.lk l with
    | some (.c k) => Nat.blt k m
    | _ => false) &&
  (match T.lk l with
    | some (.add (.c k) _) => Nat.beq k i
    | _ => false) &&
  (B.lk l).isNone &&
  (match readB S D st B T V i l s with
    | some e' => e'.beq e
    | none => false) &&
  e.vars.all fun x => freeAt T V i x && !Nat.beq x l

/-- `stepB` along the steps from index `i`. -/
def stepsB (S : Shape) (D : ℕ → ℕ) (st : SSt) (B T V : BT) (m : ℕ) :
    ℕ → List (ℕ × BSrc × LX) → Bool
  | _, [] => true
  | i, (l, s, e) :: ds => bif stepB S D st B T V m i l s e then
      stepsB S D st B T V m (i + 1) ds else false

theorem stepsB_get (S : Shape) (D : ℕ → ℕ) (st : SSt) (B T V : BT)
    (m : ℕ) : ∀ (ds : List (ℕ × BSrc × LX)) (i k l : ℕ) (s : BSrc) (e : LX),
    stepsB S D st B T V m i ds = true → ds[k]? = some (l, s, e) →
    stepB S D st B T V m (i + k) l s e = true
  | [], _, _, _, _, _, _, h => by simp at h
  | (l', s', e') :: ds, i, k, l, s, e, h, hk => by
    simp only [stepsB] at h
    cases hb : stepB S D st B T V m i l' s' e' with
    | false => rw [hb] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb, cond_true] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl, rfl⟩ := hk
        exact hb
      | succ k =>
        have := stepsB_get S D st B T V m ds (i + 1) k l s e h (by simpa using hk)
        rwa [show i + (k + 1) = i + 1 + k by omega]

/-- What `readB` gives is the label's value where the state is nonzero. -/
theorem readB_sound (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms) (p w : ℕ)
    (D : ℕ → ℕ) (st : SSt) (ds : List (ℕ × BSrc × LX)) (V : BT)
    (i l : ℕ) (s : BSrc) (e : LX) (a : ℕ → ℕ)
    (h : readB S D st (toBT st.bs) (toBT (tagE 0 ds)) V i l s = some e)
    (ha : ∀ k < i, ∀ y s e, ds[k]? = some (y, s, e) → a y = e.eval a)
    (hl : a l < D l)
    (hV : ∀ x, (V.lk x).isSome = true → a x < D x)
    (hv : sval S M P C p w st a ≠ 0) : a l = e.eval a := by
  have hleg : ∀ x, (legE (toBT st.bs) (toBT (tagE 0 ds)) i x).eval a = tval st.bs a x := by
    intro x
    rw [legE, LX.nz_eval, resE_eval ds i a ha, toBT_lk]
    rfl
  have hn : ∀ n ∈ st.ns,
      tmv p w (valW S M P C (tval (legB (toBT st.bs) (toBT (tagE 0 ds)) i n) a) n) ≠ 0 := by
    intro n hn h0
    apply hv
    unfold sval
    rw [List.prod_eq_zero (List.mem_map.2 ⟨n, hn, ?_⟩)]
    · ring
    · rw [← h0]
      congr 1
      apply valW_congr
      intro x hx
      rw [← hleg x]
      unfold tval legB
      exact congrArg (LX.eval a) (texpr_map _ x (nlegs n) hx).symm
  cases s with
  | zz q x y =>
    simp only [readB] at h
    split at h
    · next n hq =>
      exact solve_sound S M P C p w D _ l _ e h a hl (hn n (nth_mem n _ _ hq))
    · exact absurd h (by simp)
  | bs q r =>
    simp only [readB] at h
    split at h
    · next n hq =>
      split at h
      · next e₀ h₀ =>
        cases hb : e₀.vars.all (fun x => (V.lk x).isSome) with
        | false => rw [hb] at h; exact absurd h (by simp)
        | true =>
          rw [hb, cond_true, Option.some.injEq] at h
          subst h
          rw [LX.sdm_eval D a e₀ fun x hx => hV x (List.all_eq_true.1 hb x hx)]
          exact solve_sound S M P C p w D _ l _ e₀ h₀ a hl (hn n (nth_mem n _ _ hq))
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | cn q =>
    simp only [readB] at h
    split at h
    · next q' hq =>
      refine solve_sound S M P C p w D _ l _ e h a hl ?_
      intro h0
      apply hv
      unfold sval
      rw [List.prod_eq_zero (List.mem_map.2 ⟨q', nth_mem q' _ _ hq, ?_⟩)]
      · ring
      · rw [← h0]
        simp only [sfac, cval, LX.nz_eval, resE_eval ds i a ha]
    · exact absurd h (by simp)

/-! ## The last state -/

theorem blook_mem (x : ℕ) (e : LX) : ∀ bs : List (ℕ × LX), blook bs x = some e → (x, e) ∈ bs
  | [], h => by simp [blook] at h
  | (y, e') :: bs, h => by
    simp only [blook] at h
    split_ifs at h with hy
    · rw [Option.some.injEq] at h; subst hy; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (blook_mem x e bs h)

theorem blook_some (x : ℕ) (e : LX) : ∀ bs : List (ℕ × LX), (x, e) ∈ bs →
    (blook bs x).isSome = true
  | [], h => by simp at h
  | (y, e') :: bs, h => by
    simp only [blook]
    split_ifs with hy
    · rfl
    · refine blook_some x e bs ((List.mem_cons.1 h).resolve_left fun h' => hy ?_)
      exact (congrArg Prod.fst h').symm

/-- A step's label read from the last bindings `E`. -/
def rdE (E T : BT) (y : ℕ) : LX :=
  match T.lk y with
  | some _ => (E.lk y).getD (.v y)
  | none => .v y

/-- The last expression of `x`. -/
def finE (E B T : BT) (x : ℕ) : LX :=
  ((match T.lk x with
    | some (.add _ e) => e
    | _ => (B.lk x).getD (.v x)).bind (rdE E T)).nz

/-- A step's last expression is below its label's dimension and reads summed or boundary labels
no step binds. -/
def lastB (D : ℕ → ℕ) (E T V : BT) (d : ℕ × BSrc × LX) : Bool :=
  match E.lk d.1 with
  | some e => Nat.blt (e.ub D) (D d.1) &&
      e.vars.all fun x => (V.lk x).isSome && (T.lk x).isNone
  | none => false

theorem lastB_get (D : ℕ → ℕ) (E T V : BT) (d : ℕ × BSrc × LX) (h : lastB D E T V d = true) :
    ∃ e, E.lk d.1 = some e ∧ e.ub D < D d.1 ∧
      ∀ x ∈ e.vars, (V.lk x).isSome = true ∧ T.lk x = none := by
  unfold lastB at h
  split at h
  · next e he =>
    simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨e, he, by simpa [Nat.blt_eq] using h.1, h.2⟩
  · exact absurd h Bool.false_ne_true

/-- The constraint `q.2` is `q.1` under the steps' last expressions. -/
def consB (E T : BT) (q : (ℕ × LX) × (ℕ × LX)) : Bool :=
  Nat.beq q.1.1 q.2.1 && ((q.1.2.bind (rdE E T)).nz).beq q.2.2

theorem consB_eq (E T : BT) : ∀ cs cs' : List (ℕ × LX), Nat.beq cs.length cs'.length = true →
    (cs.zip cs').all (consB E T) = true → cs' = cs.map fun q => (q.1, (q.2.bind (rdE E T)).nz)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (N, e) :: cs, (N', e') :: cs', hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, consB, Bool.and_eq_true] at h
    rw [List.map_cons, ← consB_eq E T cs cs' (by simpa using hl) h.2, ← LX.beq_eq _ _ h.1.2,
      Nat.eq_of_beq_eq_true h.1.1]

/-- A check of the elements from index `i` by its next `k` and the ones after them. -/
theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i k : ℕ)
    (h : ((l.drop i).take k).all p = true) (h' : (l.drop (i + k)).all p = true) :
    (l.drop i).all p = true := by
  rw [← List.take_append_drop k (l.drop i), List.drop_drop, List.all_append, h, h']
  rfl

/-- Equality of lists of numbers. -/
def natsB : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natsB xs ys
  | _, _ => false

theorem natsB_eq : ∀ xs ys : List ℕ, natsB xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natsB] at h
  | _ :: _, [], h => by simp [natsB] at h
  | x :: xs, y :: ys, h => by
    simp only [natsB, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, natsB_eq xs ys h.2]

/-- A shape's dimensions as a trie. -/
def dimT (S : Shape) : BT := toBT (S.labs.map fun q => (q.1, .c (S.dimv q.2)))

/-- A label's dimension read from the trie, `d` for the others. -/
def dimF (DT : BT) (d x : ℕ) : ℕ :=
  match DT.lk x with
  | some (.c k) => k
  | _ => d

theorem dimF_eq (S : Shape) : dimF (dimT S) (S.dimv 0) = S.dim := by
  funext x
  have h : ∀ ls : List (ℕ × ℕ), blook (ls.map fun q => (q.1, LX.c (S.dimv q.2))) x =
      (ls.lookup x).map fun i => LX.c (S.dimv i) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons q ls ih =>
      obtain ⟨y, i⟩ := q
      simp only [List.map_cons, blook, List.lookup_cons]
      by_cases hy : y = x
      · subst hy; simp
      · have hy' : (x == y) = false := by simpa using fun h => hy h.symm
        rw [if_neg hy, hy', ih]
  unfold dimF dimT Shape.dim
  rw [toBT_lk, h]
  cases S.labs.lookup x <;> rfl

/-- The steps from index `i` check. -/
def restB (S : Shape) (U R : List ℕ) (st : SSt) (ds : List (ℕ × BSrc × LX)) (i : ℕ) : Bool :=
  stepsB S (dimF (dimT S) (S.dimv 0)) st (toBT st.bs) (toBT (tagE 0 ds))
    (toBT (tagN 0 (R ++ U))) R.length i (ds.drop i)

/-- The `k` steps from index `i` check. -/
def chunkB (S : Shape) (U R : List ℕ) (st : SSt) (ds : List (ℕ × BSrc × LX)) (i k : ℕ) : Bool :=
  stepsB S (dimF (dimT S) (S.dimv 0)) st (toBT st.bs) (toBT (tagE 0 ds))
    (toBT (tagN 0 (R ++ U))) R.length i ((ds.drop i).take k)

theorem stepsB_append (S : Shape) (D : ℕ → ℕ) (st : SSt) (B T V : BT) (m : ℕ) :
    ∀ (as bs : List (ℕ × BSrc × LX)) (i j : ℕ), as.length ≤ j →
    (as.length < j → bs = []) → stepsB S D st B T V m i as = true →
    stepsB S D st B T V m (i + j) bs = true → stepsB S D st B T V m i (as ++ bs) = true
  | [], bs, i, j, _, hb, _, h => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h
    · rw [hb hj]; rfl
  | (l, s, e) :: as, bs, i, j, hj, hb, ha, h => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    simp only [List.cons_append, stepsB] at ha ⊢
    cases hs : stepB S D st B T V m i l s e with
    | false => rw [hs] at ha; exact absurd ha Bool.false_ne_true
    | true =>
      rw [hs, cond_true] at ha
      rw [cond_true]
      refine stepsB_append S D st B T V m as bs (i + 1) j (by simpa using hj)
        (fun h' => hb (by simpa using h')) ha ?_
      rwa [show i + 1 + j = i + (j + 1) by omega]

theorem restB_chunk (S : Shape) (U R : List ℕ) (st : SSt) (ds : List (ℕ × BSrc × LX)) (i k : ℕ)
    (h : chunkB S U R st ds i k = true) (h' : restB S U R st ds (i + k) = true) :
    restB S U R st ds i = true := by
  unfold restB
  rw [← List.take_append_drop k (ds.drop i), List.drop_drop]
  refine stepsB_append _ _ _ _ _ _ _ _ _ i k (List.length_take_le _ _) (fun hl => ?_) h h'
  rw [List.length_take] at hl
  exact List.drop_eq_nil_of_le (by rw [List.length_drop] at hl; omega)

/-- The labels left are the ones no step binds, and every binding has a last expression. -/
def leftB (R R₁ : List ℕ) (st st₁ : SSt) (ds : List (ℕ × BSrc × LX)) : Bool :=
  (fun T E => natsB (R.filter fun x => (T.lk x).isNone) R₁ &&
    (st.bs.all fun b => (E.lk b.1).isSome) && Nat.beq st.cs.length st₁.cs.length)
    (toBT (tagE 0 ds)) (toBT st₁.bs)

/-- `lastB` with the tries of a batch. -/
def lastD (S : Shape) (U R : List ℕ) (st₁ : SSt) (ds : List (ℕ × BSrc × LX)) :
    ℕ × BSrc × LX → Bool :=
  lastB (dimF (dimT S) (S.dimv 0)) (toBT st₁.bs) (toBT (tagE 0 ds)) (toBT (tagN 0 (R ++ U)))

/-- A last binding is its label's last expression. -/
def bindD (st st₁ : SSt) (ds : List (ℕ × BSrc × LX)) (b : ℕ × LX) : Bool :=
  (finE (toBT st₁.bs) (toBT st.bs) (toBT (tagE 0 ds)) b.1).beq b.2

/-- `consB` with the tries of a batch. -/
def consD (st₁ : SSt) (ds : List (ℕ × BSrc × LX)) : (ℕ × LX) × (ℕ × LX) → Bool :=
  consB (toBT st₁.bs) (toBT (tagE 0 ds))

/-- The delta steps `ds` over sums, from the first state to the last. -/
theorem sym_batch (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) (U R R₁ : List ℕ) (st st₁ : SSt) (ds : List (ℕ × BSrc × LX)) (σ : ℕ → ℕ)
    (hU : ∀ x ∈ U, σ x < S.dim x)
    (hpos : posOK (toBT (tagN 0 (R ++ U))) 0 R = true) (hs : restB S U R st ds 0 = true)
    (hf : leftB R R₁ st st₁ ds = true) (hl : (ds.drop 0).all (lastD S U R st₁ ds) = true)
    (hb : (st₁.bs.drop 0).all (bindD st st₁ ds) = true)
    (hq : ((st.cs.zip st₁.cs).drop 0).all (consD st₁ ds) = true)
    (hn : st₁.ns = st.ns) (hc : st₁.c = st.c) :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R₁ (sval S M P C p w st₁) σ := by
  rw [restB, List.drop_zero] at hs
  rw [List.drop_zero] at hl hb hq
  unfold lastD at hl
  unfold bindD at hb
  unfold consD at hq
  rw [dimF_eq] at hs hl
  simp only [leftB, Bool.and_eq_true] at hf
  generalize hB : toBT st.bs = B at hs hb
  generalize hT : toBT (tagE 0 ds) = T at hs hf hl hb hq
  generalize hV : toBT (tagN 0 (R ++ U)) = V at hs hl hpos
  generalize hE : toBT st₁.bs = E at hf hl hb hq
  have hsteps := hs
  have hlast := hl
  have hbs := hb
  obtain ⟨⟨hR₁, hkeys⟩, hlen⟩ := hf
  have hR₁ := natsB_eq _ _ hR₁
  have hcs := consB_eq E T _ _ hlen hq
  have hV' : ∀ x, (V.lk x).isSome = true → x ∈ R ++ U := by
    intro x hx
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.1 hx
    rw [← hV, toBT_lk] at h
    obtain ⟨k, -, hk⟩ := blook_tagN x _ 0 e h
    exact List.mem_of_getElem? hk
  have hstep : ∀ (k l : ℕ) (s : BSrc) (e : LX), ds[k]? = some (l, s, e) →
      l ∈ R ∧ (∃ e', T.lk l = some (.add (.c k) e')) ∧ B.lk l = none ∧
      readB S S.dim st B T V k l s = some e ∧
      ∀ x ∈ e.vars, x ≠ l ∧ ∀ j e', T.lk x = some (.add (.c j) e') → k ≤ j := by
    intro k l s e hk
    have h := stepsB_get S S.dim st B T V R.length ds 0 k l s e hsteps hk
    rw [Nat.zero_add] at h
    simp only [stepB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨?_, ?_, by simpa using h3, ?_, ?_⟩
    · split at h1
      · next j hj =>
        rw [← hV, toBT_lk] at hj
        obtain ⟨j', hj', hget⟩ := blook_tagN l _ 0 _ hj
        have hlt : j < R.length := by simpa [Nat.blt_eq] using h1
        obtain rfl : j = j' := by simpa using hj'
        rw [List.getElem?_append_left hlt] at hget
        exact List.mem_of_getElem? hget
      · exact absurd h1 Bool.false_ne_true
    · split at h2
      · next j e' hj => exact ⟨e', by rw [hj, Nat.eq_of_beq_eq_true h2]⟩
      · exact absurd h2 Bool.false_ne_true
    · split at h4
      · next e' he' => rw [he', LX.beq_eq _ _ h4]
      · exact absurd h4 Bool.false_ne_true
    · intro x hx
      have h6 := List.all_eq_true.1 h5 x hx
      simp only [freeAt, Bool.and_eq_true, Bool.not_eq_true'] at h6
      refine ⟨fun hxl => ?_, fun j e' hj => ?_⟩
      · rw [hxl, Nat.beq_refl] at h6; exact Bool.noConfusion h6.2
      · have h7 := h6.1.2
        rw [hj] at h7
        exact Nat.le_of_ble_eq_true h7
  have hTm : ∀ x e, T.lk x = some e → ∃ (k : ℕ) (s : BSrc) (e' : LX), e = .add (.c k) e' ∧ ds[k]? = some (x, s, e') := by
    intro x e h
    rw [← hT, toBT_lk] at h
    obtain ⟨k, s, e', h1, h2⟩ := blook_tagE x ds 0 e h
    exact ⟨k, s, e', by simpa using h1, h2⟩
  set L := ds.map (·.1) with hLdef
  have hLget : ∀ l ∈ L, ∃ (k : ℕ) (s : BSrc) (e : LX), ds[k]? = some (l, s, e) := by
    intro l hl
    obtain ⟨⟨l', s, e⟩, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    exact ⟨k, s, e, hk⟩
  have hLT : ∀ x, x ∈ L ↔ T.lk x ≠ none := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, s, e, hk⟩ := hLget x hx
      obtain ⟨-, ⟨e', h⟩, -⟩ := hstep k x s e hk
      rw [h]; exact Option.some_ne_none _
    · intro hx
      obtain ⟨e, h⟩ := Option.ne_none_iff_exists'.1 hx
      obtain ⟨k, s, e', -, hk⟩ := hTm x e h
      exact List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩
  have hLn : L.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj hq
    have hj' : j < ds.length := by simpa [hLdef] using hj
    have hi' : i < ds.length := lt_trans hij hj'
    rw [hLdef, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj', Option.map_some, Option.map_some, Option.some.injEq] at hq
    obtain ⟨-, ⟨e₁, h₁⟩, -⟩ := hstep i ds[i].1 ds[i].2.1 ds[i].2.2 (List.getElem?_eq_getElem hi')
    obtain ⟨-, ⟨e₂, h₂⟩, -⟩ := hstep j ds[j].1 ds[j].2.1 ds[j].2.2 (List.getElem?_eq_getElem hj')
    rw [hq, h₂] at h₁
    simp only [Option.some.injEq, LX.add.injEq, LX.c.injEq] at h₁
    omega
  have hLR : ∀ l ∈ L, l ∈ R := fun l hl => by
    obtain ⟨k, s, e, hk⟩ := hLget l hl
    exact (hstep k l s e hk).1
  have hRn : R.Nodup := posOK_nodup V R hpos
  have hm₁ : ∀ x, x ∈ R₁ ↔ x ∈ R ∧ x ∉ L := by
    intro x
    rw [← hR₁, List.mem_filter, hLT]
    simp
  have hperm : R.Perm (R₁ ++ L) := by
    rw [List.perm_ext_iff_of_nodup hRn]
    · intro x
      rw [List.mem_append, hm₁]
      constructor
      · intro hx
        by_cases h : x ∈ L
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
      · rintro (h | h)
        · exact h.1
        · exact hLR x h
    · rw [List.nodup_append]
      refine ⟨hR₁ ▸ hRn.filter _, hLn, ?_⟩
      intro x hx y hy hxy
      exact ((hm₁ x).1 hx).2 (hxy ▸ hy)
  -- the last bindings evaluated
  have hE' : ∀ τ x, tval st₁.bs τ x = ((E.lk x).getD (.v x)).eval τ := by
    intro τ x
    rw [← hE, toBT_lk]
    rfl
  have hfin : ∀ x e, E.lk x = some e → e = finE E B T x := by
    intro x e h
    rw [← hE, toBT_lk] at h
    exact (LX.beq_eq _ _ (List.all_eq_true.1 hbs _ (blook_mem x e _ h))).symm
  have hLE : ∀ l ∈ L, ∃ e, E.lk l = some e ∧ e.ub S.dim < S.dim l ∧
      ∀ x ∈ e.vars, (V.lk x).isSome = true ∧ T.lk x = none := by
    intro l hl
    obtain ⟨k, s, e, hk⟩ := hLget l hl
    exact lastB_get S.dim E T V (l, s, e) (List.all_eq_true.1 hlast _ (List.mem_of_getElem? hk))
  let v : ℕ → (ℕ → ℕ) → ℕ := fun l τ => tval st₁.bs τ l
  have hrd : ∀ τ x, (rdE E T x).eval τ = solveAt L v τ x := by
    intro τ x
    unfold rdE solveAt
    cases h : T.lk x with
    | none => rw [if_neg fun hx => (hLT x).1 hx h]; rfl
    | some e =>
      rw [if_pos ((hLT x).2 (by rw [h]; exact Option.some_ne_none _))]
      exact (hE' τ x).symm
  have hbind : ∀ τ (e : LX), ((e.bind (rdE E T)).nz).eval τ = e.eval (solveAt L v τ) := by
    intro τ e
    rw [LX.nz_eval]
    exact LX.bind_eval _ _ _ e fun x _ => hrd τ x
  have hbound : ∀ τ : ℕ → ℕ, (∀ x ∉ R, τ x = σ x) → (∀ x ∈ R, τ x < S.dim x) →
      ∀ x, (V.lk x).isSome = true → τ x < S.dim x := by
    intro τ h1 h2 x hx
    by_cases hxR : x ∈ R
    · exact h2 x hxR
    · rw [h1 x hxR]
      exact hU x ((List.mem_append.1 (hV' x hx)).resolve_left hxR)
  rw [sumR_solve S.dim R R₁ L (sval S M P C p w st) v σ hperm hLn]
  · apply sumR_congr
    intro τ _ _
    have ht : tval st.bs (solveAt L v τ) = tval st₁.bs τ := by
      funext x
      have hBx : tval st.bs (solveAt L v τ) x =
          ((B.lk x).getD (.v x)).eval (solveAt L v τ) := by
        rw [← hB, toBT_lk]; rfl
      rw [hBx]
      by_cases hx : x ∈ L
      · obtain ⟨k, s, e, hk⟩ := hLget x hx
        rw [(hstep k x s e hk).2.2.1]
        simp [LX.eval, solveAt, hx, v]
      · have hTx : T.lk x = none := by
          by_contra h; exact hx ((hLT x).2 h)
        rw [hE']
        cases h : E.lk x with
        | some e =>
          rw [hfin x e h, Option.getD_some, finE, hTx, hbind]
        | none =>
          cases hb : B.lk x with
          | none => simp [LX.eval, solveAt, hx]
          | some e =>
            rw [← hB, toBT_lk] at hb
            have := List.all_eq_true.1 hkeys _ (blook_mem x e _ hb)
            rw [h] at this
            exact absurd this (by simp)
    simp only [sval, ht, hn, hc, hcs, List.map_map, Function.comp_def, cval, hbind]
  · intro l hl τ h1 h2
    obtain ⟨e, h, hub, hvars⟩ := hLE l hl
    simp only [v, hE', h, Option.getD_some]
    refine lt_of_le_of_lt (LX.eval_le_ub S.dim τ e fun x hx => ?_) hub
    obtain ⟨hxV, hxT⟩ := hvars x hx
    have hxL : x ∉ L := fun h' => (hLT x).1 h' hxT
    by_cases hxR : x ∈ R
    · exact h2 x ((hm₁ x).2 ⟨hxR, hxL⟩)
    · rw [h1 x fun h' => hxR ((hm₁ x).1 h').1]
      exact hU x ((List.mem_append.1 (hV' x hxV)).resolve_left hxR)
  · intro l hl τ τ' h
    obtain ⟨e, h', -, hvars⟩ := hLE l hl
    simp only [v, hE', h', Option.getD_some]
    exact LX.eval_congr τ τ' e fun x hx => h x fun hxL => (hLT x).1 hxL (hvars x hx).2
  · intro τ h1 h2 hne
    have hb := hbound τ h1 h2
    have hraw : ∀ (k l : ℕ) (s : BSrc) (e : LX), ds[k]? = some (l, s, e) → τ l = e.eval τ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro l s e hk
        obtain ⟨hlR, -, -, hread, -⟩ := hstep k l s e hk
        rw [← hB, ← hT] at hread
        exact readB_sound S M P C p w S.dim st ds V k l s e τ hread ih (h2 l hlR) hb hne
    have hlastv : ∀ n k, ds.length - k = n → ∀ (l : ℕ) (s : BSrc) (e : LX), ds[k]? = some (l, s, e) →
        τ l = v l τ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k hn l s e hk
        have hkl : k < ds.length := (List.getElem?_eq_some_iff.1 hk).1
        have hl : l ∈ L := List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩
        obtain ⟨-, ⟨e', hTl⟩, -, -, hvars⟩ := hstep k l s e hk
        obtain ⟨k', s', e'', h3, h4⟩ := hTm l _ hTl
        simp only [LX.add.injEq, LX.c.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        obtain ⟨-, rfl⟩ : s = s' ∧ e = e' := by simpa using hk.symm.trans h4
        obtain ⟨ê, h, -⟩ := hLE l hl
        simp only [v, hE', h, Option.getD_some]
        rw [hfin l ê h, finE, hTl, hbind, hraw k l s e hk]
        apply LX.eval_congr
        intro x hx
        unfold solveAt
        split_ifs with hxL
        · obtain ⟨hxl, hj⟩ := hvars x hx
          obtain ⟨ex, hex⟩ := Option.ne_none_iff_exists'.1 ((hLT x).1 hxL)
          obtain ⟨j, sx, ex', rfl, hjx⟩ := hTm x ex hex
          have hkj := hj j ex' hex
          have hjk : j ≠ k := by
            rintro rfl
            rw [hk] at hjx
            simp only [Option.some.injEq, Prod.mk.injEq] at hjx
            exact hxl hjx.1.symm
          have hjl : j < ds.length := (List.getElem?_eq_some_iff.1 hjx).1
          exact ih (ds.length - j) (by omega) j rfl x sx ex' hjx
        · rfl
    intro l hl
    obtain ⟨k, s, e, hk⟩ := hLget l hl
    exact hlastv _ k rfl l s e hk

/-! ## Geometric steps in parts -/

theorem tagN_look (x : ℕ) : ∀ (xs : List ℕ) (i : ℕ), blook (tagN i xs) x = none → x ∉ xs
  | [], _, _ => List.not_mem_nil
  | y :: ys, i, h => by
    simp only [tagN, blook] at h
    split_ifs at h with hy
    exact fun hx => (List.mem_cons.1 hx).elim (fun e => hy e.symm) (tagN_look x ys (i + 1) h)

/-- `nfreeK` with `K` read from a trie. -/
def nfreeT (bs : List (ℕ × LX)) (l : ℕ) (K : List ℕ) (ns : List Node) : Bool :=
  natsB (kmen bs l) K && (fun T => ns.all fun n => (nlegs n).all fun x => (BT.lk T x).isNone)
    (toBT (tagN 0 K))

theorem nfreeT_K (bs : List (ℕ × LX)) (l : ℕ) (K : List ℕ) (ns : List Node)
    (h : nfreeT bs l K ns = true) : nfreeK bs l K ns = true := by
  simp only [nfreeT, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  simp only [nfreeK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨natsB_eq _ _ h.1, fun n hn x hx => ?_⟩
  have := tagN_look x K 0 (by rw [← toBT_lk]; exact h.2 n hn x hx)
  simpa using this

/-- `gOKp` without its checks of the groups and of the other nodes. -/
def gOKq (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (U R : List ℕ) (st : SSt) (l : ℕ)
    (fs zs : List Node) (gs : List GPg) (ns' : List Node) (Xs : List LX) : Bool :=
  R.contains l && blook st.bs l == none &&
    fs.map (fterm S M P st.bs (S.dim l) l) == Xs.map some &&
    fs.all (fun n => n.kind != .F || S.dimv n.dim == S.dim l) && decide (0 < S.dim l) &&
    M % S.dim l == 0 && permRm st.ns (fs ++ zs ++ gnodes gs) ns' &&
    zs.all (zone S P U R st.bs) && st.cs.all (fun q => !q.2.vars.contains l || ctaut q)

/-- `sym_gstepp` with the checks of the groups and of the other nodes apart. -/
theorem sym_gsteppC (S : Shape) (M : ℕ) (P : ℕ → ℕ → ℕ × List ℤ) (C : ℕ → ℕ → Terms)
    (p w : ℕ) [Fact p.Prime] (hw : IsPrimitiveRoot (w : ZMod p) M) (hM : 0 < M)
    (U R R' : List ℕ) (st st' : SSt) (l : ℕ) (K : List ℕ) (fs zs : List Node) (gs : List GPg)
    (ns' : List Node) (Xs : List LX) (σ : ℕ → ℕ) (hU : ∀ x ∈ U, σ x < S.dim x)
    (hR : R.Perm (R' ++ [l])) (h : gOKq S M P U R st l fs zs gs ns' Xs = true)
    (hg : (gs.drop 0).all (gpg S M P U R st.bs (S.dim l) l) = true)
    (hn : nfreeT st.bs l K ns' = true)
    (hst : gapplyp p (S.dim l) l gs ns' Xs st = st') :
    sumR S.dim R (sval S M P C p w st) σ = sumR S.dim R' (sval S M P C p w st') σ := by
  apply sym_gstepp S M P C p w hw hM U R R' st st' l K fs zs gs ns' Xs σ hU hR ?_ hst
  simp only [gOKq, Bool.and_eq_true] at h
  simp only [gOKp, Bool.and_eq_true]
  exact ⟨⟨⟨h.1, hg⟩, nfreeT_K _ _ _ _ hn⟩, h.2⟩

end ArchytasZX
