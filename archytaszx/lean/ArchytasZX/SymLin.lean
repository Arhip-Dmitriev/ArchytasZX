/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.DiagramBridge
import ArchytasZX.KRec
import ArchytasZX.SymNorm
import ArchytasZX.Weights

/-!
# Phaseless networks of one dimension by linear forms

A network of phaseless Z and X spiders and Fourier boxes over one dimension `d` is a sum of
characters over the solutions of linear equations. The certificate `Cert` types every label: the
type changes across a Fourier box, the boundary has type z. Each label has an integer form over
free labels of its type (`V`), read off the spiders in the order `rk`; the phase becomes
`∑ u, u * R u` over the free x-labels `u`, whose sums leave `R u = 0`; these rows are solved for
the free z-labels and part of the boundary (`C`, in the order `rk2`). `eval_lin` gives the entry
as a power of `√d` times the indicator of the boundary equations.
-/

namespace ArchytasZX
namespace SymLin

open Finset KRec

theorem om_dvd (M : ℕ) (hM : 0 < M) (A B : ℤ) (h : (M : ℤ) ∣ A - B) : om M ^ A = om M ^ B := by
  obtain ⟨k, hk⟩ := h
  have hz := om_ne_zero _ hM
  rw [show A = B + (M : ℤ) * k by omega, zpow_add₀ hz, zpow_mul, zpow_natCast, om_pow_self _ hM,
    one_zpow, mul_one]

/-- An integer linear form: labels with coefficients. -/
abbrev LF := List (ℕ × ℤ)

/-- The form's value at `ν`. -/
def lv (ν : ℕ → ℤ) (f : LF) : ℤ := (f.map fun p => p.2 * ν p.1).sum

@[simp] theorem lv_nil (ν : ℕ → ℤ) : lv ν [] = 0 := rfl

@[simp] theorem lv_cons (ν : ℕ → ℤ) (p : ℕ × ℤ) (f : LF) :
    lv ν (p :: f) = p.2 * ν p.1 + lv ν f := by simp [lv]

theorem lv_append (ν : ℕ → ℤ) (f g : LF) : lv ν (f ++ g) = lv ν f + lv ν g := by simp [lv]

theorem lv_congr (ν ν' : ℕ → ℤ) (f : LF) (h : ∀ p ∈ f, ν p.1 = ν' p.1) : lv ν f = lv ν' f := by
  unfold lv
  rw [List.map_congr_left fun p hp => by rw [h p hp]]

theorem lv_sub (ν ν' : ℕ → ℤ) (f : LF) : lv (fun x => ν x - ν' x) f = lv ν f - lv ν' f := by
  induction f with
  | nil => rfl
  | cons p f ih => rw [lv_cons, lv_cons, lv_cons, ih]; ring

theorem lv_dvd (d : ℤ) (ν : ℕ → ℤ) (f : LF) (h : ∀ p ∈ f, d ∣ ν p.1) : d ∣ lv ν f := by
  induction f with
  | nil => simp
  | cons p f ih =>
    rw [lv_cons]
    exact dvd_add (Dvd.dvd.mul_left (h p List.mem_cons_self) _)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ## Sums and equality of forms -/

/-- `a = b`. -/
noncomputable def beqZ (a b : ℤ) : Bool :=
  Int.rec (fun m => Int.rec (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => false) (fun n => Nat.beq m n) b) a

theorem beqZ_eq (a b : ℤ) : beqZ a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  cases a <;> cases b <;> simp [beqZ]

/-- `m - n`. -/
noncomputable def subZ (m n : ℕ) : ℤ :=
  Bool.rec (Int.negSucc (Nat.sub (Nat.sub n m) 1)) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)

theorem subZ_eq (m n : ℕ) : subZ m n = (m : ℤ) - n := by
  unfold subZ
  cases h : Nat.ble n m
  · have h' : ¬ n ≤ m := fun e => by rw [← Nat.ble_eq] at e; simp [e] at h
    simp only [Nat.sub_eq, Int.negSucc_eq]
    omega
  · have h' : n ≤ m := by simpa using h
    simp only [Nat.sub_eq, Int.ofNat_eq_natCast]
    omega

/-- `a + b`. -/
noncomputable def addZ (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => subZ m (Nat.succ n)) b)
    (fun m => Int.rec (fun n => subZ n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

theorem addZ_eq (a b : ℤ) : addZ a b = a + b := by
  cases a <;> cases b <;>
    simp only [addZ, subZ_eq, Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.succ_eq_add_one]
      <;> push_cast <;> ring

/-- `-a`. -/
noncomputable def negZ (a : ℤ) : ℤ :=
  Int.rec (fun m => Nat.rec (Int.ofNat 0) (fun n _ => Int.negSucc n) m)
    (fun m => Int.ofNat (Nat.succ m)) a

theorem negZ_eq (a : ℤ) : negZ a = -a := by
  rcases a with (_ | n) | n <;> rfl

/-- `(x, c)` before `f`, dropped where `c = 0`. -/
noncomputable def consZ (x : ℕ) (c : ℤ) (f : LF) : LF :=
  Int.rec (fun m => Bool.rec ((x, Int.ofNat m) :: f) f (Nat.beq m 0))
    (fun m => (x, Int.negSucc m) :: f) c

theorem lv_consZ (ν : ℕ → ℤ) (x : ℕ) (c : ℤ) (f : LF) : lv ν (consZ x c f) = c * ν x + lv ν f := by
  rcases c with (_ | n) | n
  · simp [consZ]
  · exact lv_cons ν _ f
  · exact lv_cons ν _ f

/-- The sum of two forms with increasing labels, zero coefficients dropped. -/
noncomputable def mrg (f : LF) : LF → LF :=
  List.rec (motive := fun _ => LF → LF) (fun g => g)
    (fun p f' ih g => List.rec (motive := fun _ => LF) (p :: f')
      (fun q g' ihg => Prod.rec (fun x a => Prod.rec (fun y b =>
        Bool.rec (q :: ihg)
          (Bool.rec (p :: ih (q :: g')) (consZ x (addZ a b) (ih g')) (Nat.beq x y))
          (Nat.ble x y)) q) p) g) f

theorem mrg_nil (g : LF) : mrg [] g = g := rfl

theorem mrg_cons_nil (p : ℕ × ℤ) (f : LF) : mrg (p :: f) [] = p :: f := rfl

theorem mrg_cons (x : ℕ) (a : ℤ) (f : LF) (y : ℕ) (b : ℤ) (g : LF) :
    mrg ((x, a) :: f) ((y, b) :: g) = bif Nat.ble x y then
      bif Nat.beq x y then consZ x (addZ a b) (mrg f g) else (x, a) :: mrg f ((y, b) :: g)
      else (y, b) :: mrg ((x, a) :: f) g := by
  have e : mrg ((x, a) :: f) ((y, b) :: g) =
      Bool.rec ((y, b) :: mrg ((x, a) :: f) g)
        (Bool.rec ((x, a) :: mrg f ((y, b) :: g)) (consZ x (addZ a b) (mrg f g)) (Nat.beq x y))
        (Nat.ble x y) := rfl
  rw [e]
  cases Nat.ble x y <;> cases Nat.beq x y <;> rfl

theorem lv_mrg (ν : ℕ → ℤ) : ∀ f g : LF, lv ν (mrg f g) = lv ν f + lv ν g
  | [], g => by rw [mrg_nil, lv_nil, zero_add]
  | (x, a) :: f, g => by
    induction g with
    | nil => rw [mrg_cons_nil, lv_nil, add_zero]
    | cons q g ihg =>
      obtain ⟨y, b⟩ := q
      rw [mrg_cons]
      cases Nat.ble x y
      · rw [Bool.cond_false, lv_cons, ihg, lv_cons ν (y, b)]; ring
      · rw [Bool.cond_true]
        cases h : Nat.beq x y
        · rw [Bool.cond_false, lv_cons, lv_mrg ν f, lv_cons ν (x, a)]; ring
        · obtain rfl := Nat.eq_of_beq_eq_true h
          rw [Bool.cond_true, lv_consZ, lv_mrg ν f, addZ_eq, lv_cons, lv_cons]; ring

/-- `c` times a form. -/
noncomputable def scl (c : ℤ) (f : LF) : LF :=
  ifK (beqZ c (Int.ofNat 1)) f (ifK (beqZ c (Int.negSucc 0))
    (List.rec [] (fun p _ ih => (p.1, negZ p.2) :: ih) f)
    (List.rec [] (fun p _ ih => (p.1, c * p.2) :: ih) f))

theorem lv_scl (ν : ℕ → ℤ) (c : ℤ) (f : LF) : lv ν (scl c f) = c * lv ν f := by
  have key : ∀ g : ℤ → ℤ, (∀ a, g a = c * a) → ∀ f : LF,
      lv ν (List.rec [] (fun p _ ih => (p.1, g p.2) :: ih) f) = c * lv ν f := by
    intro g hg f
    induction f with
    | nil => simp
    | cons p f ih =>
      simp only [lv_cons]
      rw [ih, hg]; ring
  unfold scl
  rw [ifK_eq, ifK_eq, beqZ_eq, beqZ_eq]
  by_cases h : c = Int.ofNat 1
  · rw [decide_eq_true h, Bool.cond_true, h]; exact (one_mul _).symm
  · rw [decide_eq_false h, Bool.cond_false]
    by_cases h' : c = Int.negSucc 0
    · rw [decide_eq_true h', Bool.cond_true]
      refine key negZ (fun a => ?_) f
      rw [negZ_eq, h']; exact neg_eq_neg_one_mul a
    · rw [decide_eq_false h', Bool.cond_false]
      exact key (fun a => c * a) (fun _ => rfl) f

/-- The row `r` with each label replaced by its form. -/
noncomputable def subst (V : ℕ → LF) (r : LF) : LF :=
  List.rec [] (fun p _ ih => mrg (scl p.2 (V p.1)) ih) r

theorem lv_subst (π : ℕ → ℤ) (V : ℕ → LF) : ∀ r, lv π (subst V r) = lv (fun x => lv π (V x)) r
  | [] => rfl
  | (x, c) :: r => by
    rw [lv_cons, ← lv_subst π V r, ← lv_scl, ← lv_mrg]; rfl

/-- The sum of the forms of the labels. -/
noncomputable def sumF (V : ℕ → LF) (l : List ℕ) : LF :=
  List.rec [] (fun x t ih => List.rec (V x) (fun _ _ _ => mrg (V x) ih) t) l

theorem lv_sumF (π : ℕ → ℤ) (V : ℕ → LF) : ∀ l, lv π (sumF V l) = (l.map fun x => lv π (V x)).sum
  | [] => rfl
  | [x] => by rw [List.map_singleton, List.sum_singleton]; rfl
  | x :: y :: l => by
    rw [List.map_cons, List.sum_cons, ← lv_sumF π V (y :: l), ← lv_mrg]; rfl

/-- Equality of forms. -/
noncomputable def eqF (f : LF) : LF → Bool :=
  List.rec (motive := fun _ => LF → Bool) (fun g => List.rec true (fun _ _ _ => false) g)
    (fun p _ ih g => List.rec (motive := fun _ => Bool) false (fun q g' _ =>
      Prod.rec (fun x a => Prod.rec (fun y b =>
        andK (Nat.beq x y) (andK (beqZ a b) (ih g'))) q) p) g) f

theorem eqF_ok : ∀ f g : LF, eqF f g = true → f = g
  | [], [], _ => rfl
  | (x, a) :: f, (y, b) :: g, h => by
    have h : andK (Nat.beq x y) (andK (beqZ a b) (eqF f g)) = true := h
    simp only [andK_eq, beqZ_eq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, h'⟩ := h
    rw [eqF_ok f g h']
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true

/-- Every coefficient is a multiple of `m`. -/
noncomputable def zeroM (m : ℕ) (f : LF) : Bool :=
  allK (fun p => Nat.beq (Nat.mod (Int.rec (motive := fun _ => ℕ) (fun n => n)
    (fun n => Nat.succ n) p.2) m) 0) f

theorem zeroM_ok (m : ℕ) (π : ℕ → ℤ) (f : LF) (h : zeroM m f = true) : (m : ℤ) ∣ lv π f := by
  simp only [zeroM, allK_eq, List.all_eq_true, Nat.beq_eq] at h
  induction f with
  | nil => simp
  | cons p f ih =>
    rw [lv_cons]
    refine dvd_add (Dvd.dvd.mul_right ?_ _) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    rcases p with ⟨x, n | n⟩
    · exact Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hp)
    · rw [Int.negSucc_eq, dvd_neg]
      exact_mod_cast Nat.dvd_of_mod_eq_zero hp

/-- Equality of forms modulo `m`, exact at `m = 0`. -/
noncomputable def eqM (m : ℕ) (f g : LF) : Bool :=
  ifK (Nat.beq m 0) (eqF f g) (zeroM m (mrg f (scl (-1) g)))

theorem eqM_ok (m : ℕ) (f g : LF) (h : eqM m f g = true) (π : ℕ → ℤ) :
    (m : ℤ) ∣ lv π f - lv π g := by
  unfold eqM at h
  rw [ifK_eq] at h
  cases h0 : Nat.beq m 0
  · rw [h0, Bool.cond_false] at h
    have := zeroM_ok m π _ h
    rwa [lv_mrg, lv_scl, neg_one_mul, ← sub_eq_add_neg] at this
  · rw [h0, Bool.cond_true] at h
    rw [eqF_ok _ _ h, sub_self]
    exact dvd_zero _

/-- Equality of forms, or of their coefficients modulo `m`. -/
noncomputable def eqV (m : ℕ) (f g : LF) : Bool := orK (eqF f g) (eqM m f g)

theorem eqV_ok (m : ℕ) (f g : LF) (h : eqV m f g = true) (π : ℕ → ℤ) :
    (m : ℤ) ∣ lv π f - lv π g := by
  rw [eqV, orK_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [eqF_ok _ _ h, sub_self]; exact dvd_zero _
  · exact eqM_ok m f g h π

/-- A unit. -/
def unitB : ℤ → Bool
  | .ofNat 1 => true
  | .negSucc 0 => true
  | _ => false

theorem unitB_ok (c : ℤ) (h : unitB c = true) : c = 1 ∨ c = -1 := by
  unfold unitB at h
  split at h <;> simp_all

/-- `x` occurs once in the row (not yet when `s`), with a unit coefficient, every other label has
a rank below `k`. -/
def defB (rk : ℕ → ℕ) (k x : ℕ) : Bool → LF → Bool
  | s, [] => s
  | s, (y, c) :: r =>
    bif Nat.beq y x then !s && unitB c && defB rk k x true r
    else Nat.blt (rk y) k && defB rk k x s r

theorem defB_ok (d : ℤ) (δ : ℕ → ℤ) (rk : ℕ → ℕ) (k x : ℕ) : ∀ (r : LF) (s : Bool),
    defB rk k x s r = true → (∀ p ∈ r, rk p.1 < k → d ∣ δ p.1) →
    (s = true → d ∣ lv δ r) ∧ (s = false → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ d ∣ lv δ r - u * δ x)
  | [], s, h, _ => ⟨fun _ => by simp, fun hs => by simp [defB, hs] at h⟩
  | (y, c) :: r, s, h, hd => by
    have hd' : ∀ p ∈ r, rk p.1 < k → d ∣ δ p.1 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    unfold defB at h
    cases hy : Nat.beq y x
    · rw [hy, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨h1, h2⟩ := defB_ok d δ rk k x r s h.2 hd'
      have hc := (hd (y, c) List.mem_cons_self h.1).mul_left c
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · rw [lv_cons]; exact dvd_add hc (h1 hs)
      · obtain ⟨u, hu, h3⟩ := h2 hs
        refine ⟨u, hu, ?_⟩
        rw [lv_cons, add_sub_assoc]; exact dvd_add hc h3
    · rw [hy, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hs, hu⟩, h⟩ := h
      have hyx := Nat.beq_eq.symm ▸ hy
      obtain rfl : y = x := Nat.eq_of_beq_eq_true hy
      have h1 := (defB_ok d δ rk k y r true h hd').1 rfl
      refine ⟨fun h' => by simp [hs] at h', fun _ => ⟨c, unitB_ok c hu, ?_⟩⟩
      rw [lv_cons]
      simpa using h1

/-- Rows defining each label from labels of lower rank make every residual `δ` vanish. -/
theorem solve (d : ℤ) (δ : ℕ → ℤ) (OK : ℕ → Prop) (rk : ℕ → ℕ)
    (h : ∀ x, OK x → d ∣ δ x ∨ ∃ r : LF, (∀ p ∈ r, OK p.1) ∧ d ∣ lv δ r ∧
      defB rk (rk x) x false r = true) : ∀ x, OK x → d ∣ δ x := by
  have main : ∀ n x, rk x = n → OK x → d ∣ δ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hOK
      rcases h x hOK with h | ⟨r, hr, hd, hb⟩
      · exact h
      · obtain ⟨u, hu, h1⟩ := (defB_ok d δ rk (rk x) x r false hb fun p hp hlt =>
          ih _ (hx ▸ hlt) p.1 rfl (hr p hp)).2 rfl
        have h2 : d ∣ u * δ x := by
          have := dvd_sub hd h1
          simpa using this
        rcases hu with rfl | rfl
        · simpa using h2
        · simpa using h2
  exact fun x => main _ x rfl

/-- `defB` by one recursor. -/
noncomputable def defK (rk : ℕ → ℕ) (k x : ℕ) (r : LF) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun s => s)
    (fun p _ ih s => ifK (Nat.beq p.1 x)
      (andK (notK s) (andK (orK (beqZ p.2 1) (beqZ p.2 (-1))) (ih true)))
      (andK (Nat.blt (rk p.1) k) (ih s))) r

theorem unitB_eq (c : ℤ) : (beqZ c 1 || beqZ c (-1)) = unitB c := by
  rcases c with (_ | _ | n) | (_ | n) <;> rfl

theorem defK_eq (rk : ℕ → ℕ) (k x : ℕ) : ∀ (r : LF) (s : Bool), defK rk k x r s = defB rk k x s r
  | [], _ => rfl
  | (y, c) :: r, s => by
    have e : defK rk k x ((y, c) :: r) s = ifK (Nat.beq y x)
      (andK (notK s) (andK (orK (beqZ c 1) (beqZ c (-1))) (defK rk k x r true)))
      (andK (Nat.blt (rk y) k) (defK rk k x r s)) := rfl
    rw [e, defB]
    simp only [ifK_eq, andK_eq, notK_eq, orK_eq, unitB_eq, defK_eq rk k x r, Bool.and_assoc]

/-- `defB` on a row of units given by its labels. -/
noncomputable def defX (rk : ℕ → ℕ) (k x : ℕ) (l : List ℕ) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun s => s)
    (fun y _ ih s => ifK (Nat.beq y x) (andK (notK s) (ih true)) (andK (Nat.blt (rk y) k) (ih s))) l

theorem defX_eq (rk : ℕ → ℕ) (k x : ℕ) : ∀ (r : LF) (s : Bool), (∀ p ∈ r, unitB p.2 = true) →
    defX rk k x (r.map Prod.fst) s = defB rk k x s r
  | [], _, _ => rfl
  | (y, c) :: r, s, h => by
    have e : defX rk k x (((y, c) :: r).map Prod.fst) s = ifK (Nat.beq y x)
      (andK (notK s) (defX rk k x (r.map Prod.fst) true))
      (andK (Nat.blt (rk y) k) (defX rk k x (r.map Prod.fst) s)) := rfl
    have hc : unitB c = true := h (y, c) List.mem_cons_self
    rw [e, defB]
    simp only [ifK_eq, andK_eq, notK_eq, hc, Bool.and_true,
      defX_eq rk k x r _ fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-! ## Spiders as rows -/

/-- The rows of a Z spider on the legs: the first equals each other one. -/
def rowsZ : List ℕ → List LF
  | [] => []
  | x :: xs => xs.map fun y => [(x, 1), (y, -1)]

/-- The row of an X spider: outputs minus inputs. -/
def rowX (os is : List ℕ) : LF := os.map (fun x => (x, 1)) ++ is.map fun x => (x, -1)

/-- A node's rows. -/
def nrows (n : Node) : List LF :=
  match n.kind with
  | .Z => rowsZ (n.outs ++ n.ins)
  | .X => [rowX n.outs n.ins]
  | _ => []

/-- Whether the node is a Fourier box. -/
noncomputable def isF (n : Node) : Bool := zxf n.kind false false true false

/-- One of the node's rows gives `x` from labels of rank below `k`. -/
noncomputable def defN (rk : ℕ → ℕ) (k x : ℕ) (n : Node) : Bool :=
  Node.rec (fun kd os is _ _ => zxf kd
    (List.rec false (fun y ys _ => ifK (Nat.beq y x)
      (anyK (fun z => andK (notK (Nat.beq z x)) (Nat.blt (rk z) k)) ys)
      (andK (Nat.blt (rk y) k) (anyK (fun z => Nat.beq z x) ys))) (appK os is))
    (defX rk k x (appK os is) false) false false) n

theorem defN_ok (rk : ℕ → ℕ) (k x : ℕ) (n : Node) (h : defN rk k x n = true) :
    ∃ r ∈ nrows n, defB rk k x false r = true := by
  obtain ⟨kd, os, is, dm, ph⟩ := n
  cases kd <;> try exact absurd h Bool.false_ne_true
  · have h : (List.rec false (fun y ys _ => ifK (Nat.beq y x)
      (anyK (fun z => andK (notK (Nat.beq z x)) (Nat.blt (rk z) k)) ys)
      (andK (Nat.blt (rk y) k) (anyK (fun z => Nat.beq z x) ys))) (appK os is) : Bool) = true := h
    rw [appK_eq] at h
    simp only [nrows]
    cases hL : os ++ is with
    | nil => rw [hL] at h; exact absurd h Bool.false_ne_true
    | cons y ys =>
      rw [hL] at h
      simp only [ifK_eq, andK_eq, notK_eq, anyK_eq] at h
      cases hy : Nat.beq y x
      · simp only [hy, Bool.cond_false, Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨h1, z, hz, h2⟩ := h
        refine ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩
        simp only [defB, hy, h1, h2, Bool.cond_true, Bool.cond_false]
        rfl
      · simp only [hy, Bool.cond_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨z, hz, h1, h2⟩ := h
        refine ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩
        simp only [defB, hy, h1, h2, Bool.cond_true, Bool.cond_false]
        rfl
  · have h : defX rk k x (appK os is) false = true := h
    refine ⟨rowX os is, by simp [nrows], ?_⟩
    rw [← defX_eq]
    · rw [appK_eq] at h
      simpa [rowX, Function.comp_def] using h
    · intro p hp
      simp only [rowX, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A Fourier box's exponent. -/
def phn (ν : ℕ → ℤ) (n : Node) : ℤ :=
  match n.kind, n.outs, n.ins with
  | .F, [a], [b] => ν a * ν b
  | _, _, _ => 0

/-- The power of `√d` of a node. -/
noncomputable def pw (n : Node) : ℕ := zxf n.kind 0 2 0 0

/-- The power of `1/√d` of a node. -/
noncomputable def qw (n : Node) : ℕ := zxf n.kind 0 (Nat.add (lenK n.outs) (lenK n.ins)) 1 0

/-- The kinds read: a Z or X spider with a leg, or a Fourier box with one output and input. -/
def shape (n : Node) : Bool :=
  match n.kind, n.outs, n.ins with
  | .F, [_], [_] => true
  | .Z, os, is => !(os ++ is).isEmpty
  | .X, _, _ => true
  | _, _, _ => false

theorem lv_rowX (ν : ℕ → ℤ) (os is : List ℕ) :
    lv ν (rowX os is) = (os.map ν).sum - (is.map ν).sum := by
  unfold rowX
  rw [lv_append]
  have h1 : lv ν (os.map fun x => (x, (1 : ℤ))) = (os.map ν).sum := by
    induction os with
    | nil => rfl
    | cons x os ih => simp only [List.map_cons, lv_cons, ih, List.sum_cons]; ring
  have h2 : lv ν (is.map fun x => (x, (-1 : ℤ))) = -(is.map ν).sum := by
    induction is with
    | nil => rfl
    | cons x os ih => simp only [List.map_cons, lv_cons, ih, List.sum_cons]; ring
  rw [h1, h2]; ring

theorem eq_iff_dvd {d a b : ℕ} (ha : a < d) (hb : b < d) : a = b ↔ (d : ℤ) ∣ (a : ℤ) - b := by
  constructor
  · rintro rfl; simp
  · intro h
    have h1 : ((a : ℤ) - b) = 0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega

theorem tZ_rows (d : ℕ) (φ : ℕ → ℝ) (hφ : ∀ k < d, ex (φ k) = 1) (τ : ℕ → ℕ) (P : Prop)
    [Decidable P] : ∀ L : List ℕ, L ≠ [] → (∀ l ∈ L, τ l < d) →
    (P ↔ ∀ r ∈ rowsZ L, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r) →
    tZ d φ (L.map τ) = if P then 1 else 0
  | [], h, _, _ => absurd rfl h
  | x :: xs, _, hr, hP => by
    have hx := hr x List.mem_cons_self
    rw [List.map_cons, tZ_at d _ _ (τ x) List.mem_cons_self, hφ _ hx]
    refine if_congr (Iff.trans ?_ hP.symm) rfl rfl
    simp only [rowsZ, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.forall_mem_cons, lv_cons, lv_nil, true_and, hx]
    refine forall₂_congr fun y hy => ?_
    rw [eq_comm, eq_iff_dvd hx (hr y (List.mem_cons_of_mem _ hy))]
    ring_nf

theorem tX_rows (d : ℕ) (hd : 0 < d) (φ : ℕ → ℝ) (hφ : ∀ k < d, ex (φ k) = 1) (τ : ℕ → ℕ)
    (os is : List ℕ) (P : Prop) [Decidable P]
    (hP : P ↔ (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) (rowX os is)) :
    tX d φ (os.map τ) (is.map τ) =
      rt d ^ 2 * (rt d)⁻¹ ^ (os.length + is.length) * if P then 1 else 0 := by
  rw [tX_flat d hd _ hφ, List.length_map, List.length_map, rt_sq']
  have : ((os.map τ).sum % d = (is.map τ).sum % d) ↔ P := by
    rw [hP, lv_rowX]
    have e : ∀ l : List ℕ, (((l.map τ).sum : ℕ) : ℤ) = (l.map fun x => (τ x : ℤ)).sum := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    rw [← e, ← e]
    exact ⟨fun h => Nat.modEq_iff_dvd.1 (Eq.symm h), fun h => (Nat.modEq_iff_dvd.2 h).symm⟩
  rw [if_congr this rfl rfl]
  by_cases h : P <;> simp [h, mul_comm]

theorem val_lin (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d) (hP : ∀ k, E.phase 0 k = 0)
    (n : Node) (hdim : n.dim = 0) (hph : n.ph = 0) (hs : shape n = true) (τ : ℕ → ℕ)
    (hr : ∀ l ∈ n.outs ++ n.ins, τ l < d) :
    val E τ n = rt d ^ pw n * (rt d)⁻¹ ^ qw n *
      (if ∀ r ∈ nrows n, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r then 1 else 0) *
        om d ^ phn (fun x => (τ x : ℤ)) n := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  simp only at hdim hph hr
  subst hdim hph
  have hex : ∀ k < d, ex (E.phase 0 k) = 1 := fun k _ => by rw [hP, ex_zero]
  cases k <;> try (simp [shape] at hs; done)
  · have h := tZ_rows d (E.phase 0) hex τ
      (∀ r ∈ nrows ⟨.Z, os, is, 0, 0⟩, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r) (os ++ is)
      (by simpa [shape] using hs) hr Iff.rfl
    simp only [val, hE, ← List.map_append]
    rw [h]
    simp [pw, qw, phn, zxf, lenK_eq]
  · have h := tX_rows d hd (E.phase 0) hex τ os is
      (∀ r ∈ nrows ⟨.X, os, is, 0, 0⟩, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r) (by simp [nrows])
    simp only [val, hE]
    rw [h]
    simp [pw, qw, phn, zxf, lenK_eq]
  · match os, is, hs with
    | [a], [b], _ =>
      have h : ∀ r ∈ nrows ⟨.F, [a], [b], 0, 0⟩, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r := by
        simp [nrows]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp only [val, pw, qw, phn, zxf, hE, List.map_cons, List.map_nil, fou, pow_zero, one_mul,
        pow_one, mul_one]
      rw [div_eq_mul_inv, mul_comm]
      congr 1

theorem ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] (x y : ℂ) :
    (if P ∧ Q then x * y else 0) = (if P then x else 0) * if Q then y else 0 := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h, h']

theorem prod_lin (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d) (hP : ∀ k, E.phase 0 k = 0)
    (τ : ℕ → ℕ) : ∀ ns : List Node,
    (∀ n ∈ ns, n.dim = 0 ∧ n.ph = 0 ∧ shape n = true ∧ ∀ l ∈ n.outs ++ n.ins, τ l < d) →
    prodVal E ns τ = rt d ^ (ns.map pw).sum * (rt d)⁻¹ ^ (ns.map qw).sum *
      (if ∀ n ∈ ns, ∀ r ∈ nrows n, (d : ℤ) ∣ lv (fun x => (τ x : ℤ)) r then 1 else 0) *
        om d ^ (ns.map (phn fun x => (τ x : ℤ))).sum
  | [], _ => by simp [prodVal]
  | n :: ns, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h n List.mem_cons_self
    have ih := prod_lin E d hd hE hP τ ns fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold prodVal at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, val_lin E d hd hE hP n h1 h2 h3 τ h4]
    rw [if_congr List.forall_mem_cons (mul_one (1 : ℂ)).symm rfl, ite_and_mul]
    simp only [List.map_cons, List.sum_cons, pow_add, zpow_add₀ (om_ne_zero d hd)]
    ring

/-- A sum whose summand vanishes away from `τ0` is the summand at `τ0`. -/
theorem sumOver_at (D : ℕ → ℕ) (ws : List ℕ) (hnd : ws.Nodup) (f : (ℕ → ℕ) → ℂ)
    (σ τ0 : ℕ → ℕ) (h0 : ∀ x ∉ ws, τ0 x = σ x) (hr : ∀ l ∈ ws, τ0 l < D l)
    (hs : ∀ τ, (∀ x ∉ ws, τ x = σ x) → (∀ x ∈ ws, τ x < D x) → f τ ≠ 0 →
      ∀ l ∈ ws, τ l = τ0 l) : sumOver D ws f σ = f τ0 := by
  rw [sumOver_congr D ws f (fun τ => if ∀ l ∈ ws, τ l = τ0 l then f τ else 0) σ
    (fun τ h1 h2 => by
      split_ifs with h
      · rfl
      · by_contra hne; exact h (hs τ h1 h2 hne)), sumOver_pinV ws hnd τ0 hr]
  congr 1
  funext x
  split_ifs with h
  · rfl
  · exact (h0 x h).symm

/-- The sum of characters with independent exponents over the labels `us`. -/
theorem sum_char (D : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (a : ℕ → ℤ) : ∀ us : List ℕ, us.Nodup →
    (∀ u ∈ us, D u = d) → ∀ (b : ℤ) (σ : ℕ → ℕ),
    sumOver D us (fun τ => om d ^ ((us.map fun u => (τ u : ℤ) * a u).sum + b)) σ =
      om d ^ b * if ∀ u ∈ us, (d : ℤ) ∣ a u then (d : ℂ) ^ us.length else 0
  | [], _, _, b, σ => by simp [sumOver]
  | l :: us, hn, hD, b, σ => by
    obtain ⟨hl, hn'⟩ := List.nodup_cons.1 hn
    simp only [sumOver]
    have h1 : ∀ j, sumOver D us (fun τ => om d ^ (((l :: us).map fun u => (τ u : ℤ) * a u).sum + b))
        (Function.update σ l j) = om d ^ ((j : ℤ) * a l + b) *
          if ∀ u ∈ us, (d : ℤ) ∣ a u then (d : ℂ) ^ us.length else 0 := by
      intro j
      rw [← sum_char D d hd a us hn' (fun u hu => hD u (List.mem_cons_of_mem _ hu))
        ((j : ℤ) * a l + b) (Function.update σ l j)]
      refine sumOver_congr D us _ _ _ fun τ hτ _ => ?_
      rw [List.map_cons, List.sum_cons, hτ l hl, Function.update_self]
      congr 1; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, hD l List.mem_cons_self,
      Sym.sum_om_lin d hd]
    rw [List.length_cons, if_congr (P := ∀ u ∈ l :: us, (d : ℤ) ∣ a u) List.forall_mem_cons
      (pow_succ' (d : ℂ) us.length) rfl, ite_and_mul]
    ring

/-! ## Labels defined by a combination of rows -/

/-- The label `key`: its part `A` over the combined labels; for a combined label (`cb = 1`) the
part `P` of its row and the combination `Q` of such rows that gives it; `ly` is the leg of its
row at a Z spider. -/
structure CombE where
  key : ℕ
  cb : ℕ
  ly : ℕ
  A : LF
  P : LF
  Q : LF

/-- The keys of `f` are combined labels in `g`. -/
noncomputable def keyB (e : ℕ → CombE) (g : ℕ → Bool) (f : LF) : Bool :=
  allK (fun p => andK (Nat.beq (e p.1).cb 1) (g p.1)) f

/-- The rows of the combination of `x` add up to `x` modulo `m`. -/
noncomputable def combB (m : ℕ) (e : ℕ → CombE) (g : ℕ → Bool) (x : ℕ) : Bool :=
  andK (keyB e g (e x).Q) (eqM m (subst (fun p => (e p).P) (e x).Q) [(x, 1)])

theorem keyB_ok (e : ℕ → CombE) (g : ℕ → Bool) (f : LF) (h : keyB e g f = true) :
    ∀ p ∈ f, g p.1 = true ∧ (e p.1).cb = 1 := by
  simp only [keyB, allK_eq, andK_eq, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  exact fun p hp => (h p hp).symm

theorem combB_ok (m : ℕ) (e : ℕ → CombE) (g : ℕ → Bool) (x : ℕ) (h : combB m e g x = true) :
    (∀ p ∈ (e x).Q, g p.1 = true ∧ (e p.1).cb = 1) ∧
      ∀ π, (m : ℤ) ∣ lv (fun p => lv π (e p).P) (e x).Q - π x := by
  simp only [combB, andK_eq, Bool.and_eq_true] at h
  refine ⟨keyB_ok e g _ h.1, fun π => ?_⟩
  have := eqM_ok _ _ _ h.2 π
  rwa [lv_subst, lv_cons, lv_nil, one_mul, add_zero] at this

/-- `solve` with labels defined by a combination of rows. -/
theorem solveC (d : ℤ) (δ : ℕ → ℤ) (OK : ℕ → Prop) (rk : ℕ → ℕ) (e : ℕ → CombE)
    (hA : ∀ x, OK x → ∀ p ∈ (e x).A, OK p.1 ∧ (e p.1).cb = 1)
    (h1 : ∀ x, OK x → (d ∣ δ x ∧ (e x).A = []) ∨ (e x).A = [(x, 1)] ∨
      ∃ r : LF, (∀ p ∈ r, OK p.1) ∧ d ∣ lv δ r ∧ d ∣ lv (fun y => lv δ (e y).A) r ∧
        defB rk (rk x) x false r = true)
    (h2 : ∀ x, OK x → (e x).cb = 1 →
      (∃ r : LF, (∀ p ∈ r, OK p.1) ∧ d ∣ lv δ r ∧
        d ∣ lv (fun y => lv δ (e y).A) r - lv δ (e x).P) ∧
      (∀ p ∈ (e x).Q, OK p.1 ∧ (e p.1).cb = 1) ∧
      d ∣ lv (fun p => lv δ (e p).P) (e x).Q - δ x) : ∀ x, OK x → d ∣ δ x := by
  have s1 : ∀ x, OK x → d ∣ δ x - lv δ (e x).A := by
    refine solve d (fun x => δ x - lv δ (e x).A) OK rk fun x hx => ?_
    rcases h1 x hx with ⟨h, ha⟩ | ha | ⟨r, hr, h, ha, hb⟩
    · left; simpa [ha] using h
    · left; simp [ha]
    · exact .inr ⟨r, hr, by rw [lv_sub]; exact dvd_sub h ha, hb⟩
  have s2 : ∀ x, OK x → (e x).cb = 1 → d ∣ lv δ (e x).P := by
    intro x hx hc
    obtain ⟨r, hr, h, hp⟩ := (h2 x hx hc).1
    have h3 := lv_dvd d (fun x => δ x - lv δ (e x).A) r fun p hp => s1 _ (hr p hp)
    rw [lv_sub] at h3
    have h4 : d ∣ lv (fun y => lv δ (e y).A) r := by simpa using dvd_sub h h3
    simpa using dvd_sub h4 hp
  have s3 : ∀ x, OK x → (e x).cb = 1 → d ∣ δ x := by
    intro x hx hc
    obtain ⟨-, hq, h⟩ := h2 x hx hc
    have h3 := lv_dvd d (fun p => lv δ (e p).P) (e x).Q fun p hp => s2 _ (hq p hp).1 (hq p hp).2
    simpa using dvd_sub h3 h
  intro x hx
  have h3 := lv_dvd d δ (e x).A fun p hp => s3 _ (hA x hx p hp).1 (hA x hx p hp).2
  simpa using dvd_add (s1 x hx) h3

/-- The node's rows vanish on the forms `A` modulo `m`. -/
noncomputable def rowsA (m : ℕ) (A : ℕ → LF) (n : Node) : Bool :=
  Node.rec (fun k os is _ _ => zxf k
    (List.rec true (fun x xs _ => allK (fun y => eqV m (A x) (A y)) xs) (appK os is))
    (eqV m (sumF A os) (sumF A is)) true true) n

/-- The node's row, at a Z spider the one of the leg `y`, is `P` on the forms `A` modulo `m`. -/
noncomputable def rowA (m : ℕ) (A : ℕ → LF) (y : ℕ) (P : LF) (n : Node) : Bool :=
  Node.rec (fun k os is _ _ => zxf k
    (List.rec false (fun x xs _ => andK (anyK (fun z => Nat.beq z y) xs)
      (eqM m (mrg (A x) (scl (-1) (A y))) P)) (appK os is))
    (eqM m (mrg (sumF A os) (scl (-1) (sumF A is))) P) false false) n

theorem rowsA_ok (m : ℕ) (A : ℕ → LF) (n : Node) (h : rowsA m A n = true) (π : ℕ → ℤ) :
    ∀ r ∈ nrows n, (m : ℤ) ∣ lv (fun x => lv π (A x)) r := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  intro r hr
  cases k <;> try (simp [nrows] at hr; done)
  · have h : (List.rec true (fun x xs _ => allK (fun y => eqV m (A x) (A y)) xs)
      (appK os is) : Bool) = true := h
    rw [appK_eq] at h
    simp only [nrows] at hr
    cases hL : os ++ is with
    | nil => rw [hL] at hr; simp [rowsZ] at hr
    | cons x xs =>
      rw [hL] at hr h
      simp only [allK_eq, List.all_eq_true] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      have := eqV_ok _ _ _ (h y hy) π
      simp only [lv_cons, lv_nil]
      convert this using 1
      ring
  · have h : eqV m (sumF A os) (sumF A is) = true := h
    obtain rfl : r = rowX os is := by simpa [nrows] using hr
    rw [lv_rowX, ← lv_sumF, ← lv_sumF]
    exact eqV_ok _ _ _ h π

/-- The node's row, at a Z spider the one of the leg `y`. -/
def nrow (y : ℕ) (n : Node) : LF :=
  match n.kind, n.outs ++ n.ins with
  | .Z, x :: _ => [(x, 1), (y, -1)]
  | .X, _ => rowX n.outs n.ins
  | _, _ => []

/-- `nrow y n` gives `x` from labels of rank below `k`. -/
noncomputable def defA (rk : ℕ → ℕ) (k x y : ℕ) (n : Node) : Bool :=
  Node.rec (fun kd os is _ _ => zxf kd
    (List.rec false (fun z _ _ => defK rk k x [(z, 1), (y, -1)] false) (appK os is))
    (defX rk k x (appK os is) false) false false) n

theorem defA_ok (rk : ℕ → ℕ) (k x y : ℕ) (n : Node) (h : defA rk k x y n = true) :
    defB rk k x false (nrow y n) = true := by
  obtain ⟨kd, os, is, dm, ph⟩ := n
  cases kd <;> try exact absurd h Bool.false_ne_true
  · have h : (List.rec false (fun z _ _ => defK rk k x [(z, 1), (y, -1)] false)
      (appK os is) : Bool) = true := h
    rw [appK_eq] at h
    cases hL : os ++ is with
    | nil => rw [hL] at h; exact absurd h Bool.false_ne_true
    | cons z zs =>
      rw [hL] at h
      simp only [nrow, hL]
      rw [← defK_eq]
      exact h
  · have h : defX rk k x (appK os is) false = true := h
    have e : nrow y ⟨.X, os, is, dm, ph⟩ = rowX os is := by simp [nrow]
    rw [e, ← defX_eq]
    · rw [appK_eq] at h
      simpa [rowX, Function.comp_def] using h
    · intro p hp
      simp only [rowX, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem rowA_ok (m : ℕ) (A : ℕ → LF) (y : ℕ) (P : LF) (n : Node) (h : rowA m A y P n = true) :
    nrow y n ∈ nrows n ∧
      ∀ π, (m : ℤ) ∣ lv (fun x => lv π (A x)) (nrow y n) - lv π P := by
  obtain ⟨k, os, is, dm, ph⟩ := n
  cases k <;> try exact absurd h Bool.false_ne_true
  · have h : (List.rec false (fun x xs _ => andK (anyK (fun z => Nat.beq z y) xs)
      (eqM m (mrg (A x) (scl (-1) (A y))) P)) (appK os is) : Bool) = true := h
    rw [appK_eq] at h
    simp only [nrows]
    cases hL : os ++ is with
    | nil => rw [hL] at h; exact absurd h Bool.false_ne_true
    | cons x xs =>
      rw [hL] at h
      simp only [andK_eq, anyK_eq, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨z, hz, rfl⟩, h⟩ := h
      simp only [nrow, hL]
      refine ⟨List.mem_map.2 ⟨z, hz, rfl⟩, fun π => ?_⟩
      have := eqM_ok _ _ _ h π
      rw [lv_mrg, lv_scl] at this
      simp only [lv_cons, lv_nil]
      convert this using 1
      ring
  · have h : eqM m (mrg (sumF A os) (scl (-1) (sumF A is))) P = true := h
    have e : nrow y ⟨.X, os, is, dm, ph⟩ = rowX os is := by simp [nrow]
    rw [e]
    refine ⟨by simp [nrows], fun π => ?_⟩
    have := eqM_ok _ _ _ h π
    rw [lv_mrg, lv_scl, lv_sumF, lv_sumF] at this
    rw [lv_rowX]
    convert this using 1
    ring

/-! ## The certificate -/

/-- Nodes `nd` below `m`, boundary labels below `nb`, summed labels `off + j` for `j < W`; per
label its kind (`1` free x, `0` solved x, `3` free z, `2` solved z), rank, defining node and form
over free labels; per free z-label its rank, row and form over the boundary; per free x-label the
Fourier boxes reading it with coefficients, and its row; with `cf ≠ 0` the labels `c1` and the free
z-labels `c2` defined by combinations of rows. -/
structure Cert where
  m : ℕ
  nb : ℕ
  off : ℕ
  W : ℕ
  nd : ℕ → Node
  kd : ℕ → ℕ
  rk : ℕ → ℕ
  df : ℕ → ℕ
  V : ℕ → LF
  rk2 : ℕ → ℕ
  du : ℕ → ℕ
  C : ℕ → LF
  tu : ℕ → LF
  R : ℕ → LF
  md : ℕ := 0
  cf : ℕ := 0
  c1 : ℕ → CombE := fun _ => ⟨0, 0, 0, [], [], []⟩
  c2 : ℕ → CombE := fun _ => ⟨0, 0, 0, [], [], []⟩

namespace Cert

/-- An x-label. -/
def isX (c : Cert) (l : ℕ) : Bool := Nat.ble (c.kd l) 1

/-- A summed label. -/
noncomputable def inI (c : Cert) (l : ℕ) : Bool := andK (Nat.ble c.off l) (Nat.blt l (c.off + c.W))

/-- A boundary or summed label. -/
noncomputable def inL (c : Cert) (l : ℕ) : Bool := orK (Nat.blt l c.nb) (c.inI l)

/-- Legs of one type, at least one. -/
noncomputable def homo (c : Cert) (l : List ℕ) : Bool :=
  List.rec false (fun x xs _ => ifK (c.isX x) (allK c.isX xs)
    (allK (fun y => notK (c.isX y)) xs)) l

/-- A Fourier box's x-leg. -/
noncomputable def xe (c : Cert) (n : Node) : ℕ :=
  Node.rec (fun _ os is _ _ => ifK (c.isX (hdK os)) (hdK os) (hdK is)) n

/-- A Fourier box's z-leg. -/
noncomputable def ze (c : Cert) (n : Node) : ℕ :=
  Node.rec (fun _ os is _ _ => ifK (c.isX (hdK os)) (hdK is) (hdK os)) n

/-- Node `i`: no phase, its labels known; the legs of a Z spider have one form, the outputs and
the inputs of an X spider the same sum. -/
noncomputable def nodeB (c : Cert) (i : ℕ) : Bool :=
  Node.rec (fun k os is dm ph =>
    andK (Nat.beq dm 0) (andK (Nat.beq ph 0) (andK (allK c.inL os) (andK (allK c.inL is)
      (zxf k
        (andK (c.homo (appK os is))
          (List.rec false (fun x xs _ => allK (fun y => eqV c.md (c.V x) (c.V y)) xs) (appK os is)))
        (andK (c.homo (appK os is)) (eqV c.md (sumF c.V os) (sumF c.V is)))
        (andK (shape ⟨.F, os, is, 0, 0⟩) (ifK (c.isX (hdK os)) (notK (c.isX (hdK is)))
          (c.isX (hdK is))))
        false))))) (c.nd i)

/-- The free z-label `l` is defined by its row, with `cf ≠ 0` left to `comB`. -/
noncomputable def zB (c : Cert) (l : ℕ) : Bool :=
  ifK (Nat.beq c.cf 0) (andK (c.inI (c.du l))
    (andK (Nat.beq (c.kd (c.du l)) 1) (defK c.rk2 (c.rk2 l) l (c.R (c.du l)) false))) true

/-- The free x-label `u`: its Fourier boxes, its row, the row's vanishing on `C`, modulo `md`. -/
noncomputable def uB (c : Cert) (u : ℕ) : Bool :=
  andK (DBridge.incrL ((c.tu u).map (·.1)))
    (andK (allK (fun p => andK (Nat.blt p.1 c.m) (andK (isF (c.nd p.1))
      (anyK (fun q => andK (Nat.beq q.1 u) (beqZ q.2 p.2)) (c.V (c.xe (c.nd p.1)))))) (c.tu u))
    (andK (eqM c.md (subst (fun i => c.V (c.ze (c.nd i))) (c.tu u)) (c.R u))
    (andK (allK (fun p => andK (Nat.beq (c.kd p.1) 3) (c.inL p.1)) (c.R u))
      (eqM c.md (subst c.C (c.R u)) []))))

/-- The summed label `l`. -/
noncomputable def labB (c : Cert) (l : ℕ) : Bool :=
  ifK (Nat.beq (c.kd l) 1) (andK (eqF (c.V l) [(l, 1)]) (c.uB l))
    (ifK (Nat.beq (c.kd l) 3) (andK (eqF (c.V l) [(l, 1)]) (c.zB l))
      (ifK (Nat.beq c.cf 0) (andK (Nat.blt (c.df l) c.m) (defN c.rk (c.rk l) l (c.nd (c.df l))))
        true))

/-- The boundary label `l`. -/
noncomputable def bndB (c : Cert) (l : ℕ) : Bool :=
  andK (Nat.beq (c.kd l) 3) (andK (eqF (c.V l) [(l, 1)]) (orK (eqF (c.C l) [(l, 1)]) (c.zB l)))

/-- A free z-label. -/
noncomputable def isZ (c : Cert) (l : ℕ) : Bool := andK (Nat.beq (c.kd l) 3) (c.inL l)

/-- The label `l` is free, defined by its node or combined. -/
noncomputable def com1 (c : Cert) (l : ℕ) : Bool :=
  ifK (orK (Nat.beq (c.kd l) 1) (Nat.beq (c.kd l) 3))
    (andK (notK (Nat.beq (c.c1 l).cb 1)) (eqF (c.c1 l).A []))
    (andK (Nat.blt (c.df l) c.m) (andK (keyB c.c1 c.inL (c.c1 l).A)
      (ifK (Nat.beq (c.c1 l).cb 1)
        (andK (eqF (c.c1 l).A [(l, 1)])
          (andK (rowA c.md (fun x => (c.c1 x).A) (c.c1 l).ly (c.c1 l).P (c.nd (c.df l)))
            (combB c.md c.c1 c.inL l)))
        (orK (andK (defN c.rk (c.rk l) l (c.nd (c.df l)))
            (rowsA c.md (fun x => (c.c1 x).A) (c.nd (c.df l))))
          (andK (defA c.rk (c.rk l) l (c.c1 l).ly (c.nd (c.df l)))
            (rowA c.md (fun x => (c.c1 x).A) (c.c1 l).ly [] (c.nd (c.df l))))))))

/-- The free z-label `l` is a free boundary label, defined by its row or combined. -/
noncomputable def com2 (c : Cert) (l : ℕ) : Bool :=
  orK (andK (notK (Nat.beq (c.c2 l).cb 1)) (andK (eqF (c.c2 l).A [])
      (andK (Nat.blt l c.nb) (eqF (c.C l) [(l, 1)]))))
    (andK (c.inI (c.du l)) (andK (Nat.beq (c.kd (c.du l)) 1) (andK (keyB c.c2 c.isZ (c.c2 l).A)
      (ifK (Nat.beq (c.c2 l).cb 1)
        (andK (eqF (c.c2 l).A [(l, 1)])
          (andK (eqM c.md (subst (fun x => (c.c2 x).A) (c.R (c.du l))) (c.c2 l).P)
            (combB c.md c.c2 c.isZ l)))
        (andK (defK c.rk2 (c.rk2 l) l (c.R (c.du l)) false)
          (eqM c.md (subst (fun x => (c.c2 x).A) (c.R (c.du l))) []))))))

/-- `com1` and, at a free z-label, `com2`. -/
noncomputable def comB (c : Cert) (l : ℕ) : Bool :=
  andK (c.com1 l) (ifK (Nat.beq (c.kd l) 3) (c.com2 l) true)

/-- The entries read at Fourier box `i`. -/
noncomputable def cA (c : Cert) (i : ℕ) : ℕ :=
  ifK (isF (c.nd i)) (lenK (c.V (c.xe (c.nd i)))) 0

/-- The Fourier boxes at the label `l`. -/
noncomputable def cB (c : Cert) (l : ℕ) : ℕ := ifK (Nat.beq (c.kd l) 1) (lenK (c.tu l)) 0

/-- `1` at a free x-label. -/
noncomputable def cU (c : Cert) (l : ℕ) : ℕ := ifK (Nat.beq (c.kd l) 1) 1 0

end Cert

/-- `f` at `a, …, a + k - 1` summed. -/
def nsum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => f a + nsum f k (a + 1)

theorem nsum_eq (f : ℕ → ℕ) : ∀ k a, nsum f k a = ((List.range' a k).map f).sum
  | 0, _ => rfl
  | k + 1, a => by rw [nsum, nsum_eq f k (a + 1), List.range'_succ, List.map_cons, List.sum_cons]

theorem nsum_cat (f : ℕ → ℕ) (a b c j k x y z : ℕ) (hb : a + j = b) (hc : j + k = c)
    (hz : x + y = z) (h1 : nsum f j a = x) (h2 : nsum f k b = y) : nsum f c a = z := by
  subst hb hc hz h1 h2
  rw [nsum_eq, nsum_eq, nsum_eq, ← List.sum_append, ← List.map_append, List.range'_append_1]

/-- `f` holds at `a, …, a + k - 1`. -/
noncomputable def allR (f : ℕ → Bool) (k a : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => andK (f a) (ih (Nat.succ a))) k a

theorem allR_succ (f : ℕ → Bool) (k a : ℕ) : allR f (k + 1) a = (f a && allR f k (a + 1)) :=
  andK_eq _ _

theorem allR_ok (f : ℕ → Bool) : ∀ k a, allR f k a = true → ∀ i, a ≤ i → i < a + k → f i = true
  | 0, _, _, i, h1, h2 => by omega
  | k + 1, a, h, i, h1, h2 => by
    simp only [allR_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact allR_ok f k (a + 1) h.2 i h1 (by omega)

theorem allR_cat (f : ℕ → Bool) (a b c j k : ℕ) (hb : a + j = b) (hc : j + k = c)
    (h1 : allR f j a = true) (h2 : allR f k b = true) : allR f c a = true := by
  subst hb hc
  induction j generalizing a with
  | zero => simpa using h2
  | succ j ih =>
    simp only [allR_succ, Bool.and_eq_true] at h1
    rw [Nat.succ_add]
    simp only [allR_succ, h1.1, Bool.true_and]
    exact ih (a + 1) h1.2 (by rwa [show a + 1 + j = a + (j + 1) by omega])

/-- The certificate's network. -/
def Cert.net (c : Cert) : Net :=
  ⟨(List.range' 0 c.m).map c.nd, (List.range c.W).map (c.off + ·), List.range c.nb⟩

/-- The nodes `a, …, a + k - 1` pass `nodeB`, their powers of `√d` and `1/√d` and the entries read
add up to `p`, `q` and `r`. -/
noncomputable def Cert.runN (c : Cert) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ p q r => andK (Nat.beq p 0) (andK (Nat.beq q 0) (Nat.beq r 0)))
    (fun _ ih a p q r => andK (c.nodeB a) (andK (Nat.ble (pw (c.nd a)) p)
      (andK (Nat.ble (qw (c.nd a)) q) (andK (Nat.ble (c.cA a) r)
        (ih (Nat.succ a) (Nat.sub p (pw (c.nd a))) (Nat.sub q (qw (c.nd a)))
          (Nat.sub r (c.cA a))))))) k

/-- The statement of `runN` on `[a, b)`. -/
structure Cert.NR (c : Cert) (a k p q r : ℕ) : Prop where
  node : allR c.nodeB k a = true
  pw : nsum (fun i => SymLin.pw (c.nd i)) k a = p
  qw : nsum (fun i => SymLin.qw (c.nd i)) k a = q
  cA : nsum c.cA k a = r

theorem Cert.runN_ok (c : Cert) : ∀ k a p q r, c.runN k a p q r = true → c.NR a k p q r
  | 0, _, p, q, r, h => by
    have h : andK (Nat.beq p 0) (andK (Nat.beq q 0) (Nat.beq r 0)) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | k + 1, a, p, q, r, h => by
    have h : andK (c.nodeB a) (andK (Nat.ble (SymLin.pw (c.nd a)) p)
      (andK (Nat.ble (SymLin.qw (c.nd a)) q) (andK (Nat.ble (c.cA a) r)
        (c.runN k (a + 1) (p - SymLin.pw (c.nd a)) (q - SymLin.qw (c.nd a)) (r - c.cA a))))) =
          true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have i := Cert.runN_ok c k _ _ _ _ h5
    exact ⟨by rw [allR_succ, h1, i.node]; rfl, by rw [nsum, i.pw]; omega, by rw [nsum, i.qw]; omega,
      by rw [nsum, i.cA]; omega⟩

theorem Cert.NR.cat {c : Cert} {a b j k n p q r p' q' r' x y z : ℕ} (h : c.NR a j p q r)
    (g : c.NR b k p' q' r') (hb : a + j = b) (hn : j + k = n) (hx : p + p' = x) (hy : q + q' = y)
    (hz : r + r' = z) : c.NR a n x y z :=
  ⟨allR_cat _ a b n j k hb hn h.node g.node, nsum_cat _ a b n j k _ _ _ hb hn hx h.pw g.pw,
    nsum_cat _ a b n j k _ _ _ hb hn hy h.qw g.qw, nsum_cat _ a b n j k _ _ _ hb hn hz h.cA g.cA⟩

/-- The labels `a, …, a + k - 1` pass `labB`, their Fourier boxes add up to `r`, the free x-labels
among them to `u`. -/
noncomputable def Cert.runL (c : Cert) (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ r u => andK (Nat.beq r 0) (Nat.beq u 0))
    (fun _ ih a r u => andK (c.labB a) (andK (Nat.ble (c.cB a) r) (andK (Nat.ble (c.cU a) u)
      (ih (Nat.succ a) (Nat.sub r (c.cB a)) (Nat.sub u (c.cU a)))))) k

/-- The statement of `runL` on `[a, b)`. -/
structure Cert.LR (c : Cert) (a k r u : ℕ) : Prop where
  lab : allR c.labB k a = true
  cB : nsum c.cB k a = r
  cU : nsum c.cU k a = u

theorem Cert.runL_ok (c : Cert) : ∀ k a r u, c.runL k a r u = true → c.LR a k r u
  | 0, _, r, u, h => by
    have h : andK (Nat.beq r 0) (Nat.beq u 0) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | k + 1, a, r, u, h => by
    have h : andK (c.labB a) (andK (Nat.ble (c.cB a) r) (andK (Nat.ble (c.cU a) u)
      (c.runL k (a + 1) (r - c.cB a) (u - c.cU a)))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have i := Cert.runL_ok c k _ _ _ h4
    exact ⟨by rw [allR_succ, h1, i.lab]; rfl, by rw [nsum, i.cB]; omega, by rw [nsum, i.cU]; omega⟩

theorem Cert.LR.cat {c : Cert} {a b j k n r u r' u' x y : ℕ} (h : c.LR a j r u)
    (g : c.LR b k r' u') (hb : a + j = b) (hn : j + k = n) (hx : r + r' = x) (hy : u + u' = y) :
    c.LR a n x y :=
  ⟨allR_cat _ a b n j k hb hn h.lab g.lab, nsum_cat _ a b n j k _ _ _ hb hn hx h.cB g.cB,
    nsum_cat _ a b n j k _ _ _ hb hn hy h.cU g.cU⟩

/-- With `cf ≠ 0` every label passes `comB`. -/
def Cert.Com (c : Cert) : Prop :=
  c.cf = 0 ∨ allR c.comB c.W c.off = true ∧ allR c.comB c.nb 0 = true

/-- The certificate's checks for the network `N`. -/
structure Cert.OK (c : Cert) (N : Net) : Prop where
  nodes : N.nodes = (List.range' 0 c.m).map c.nd
  int : N.int = (List.range c.W).map (c.off + ·)
  bnd : N.bnd = List.range c.nb
  le : c.nb ≤ c.off
  node : allR c.nodeB c.m 0 = true
  lab : allR c.labB c.W c.off = true
  bn : allR c.bndB c.nb 0 = true
  cnt : nsum c.cA c.m 0 = nsum c.cB c.W c.off
  com : c.Com

namespace Cert

/-! ## Soundness -/

/-- `ν` on the free x-labels. -/
def fx (c : Cert) (ν : ℕ → ℤ) (k : ℕ) : ℤ := if c.kd k = 1 then ν k else 0

/-- `ν` on the free z-labels. -/
def fz (c : Cert) (ν : ℕ → ℤ) (k : ℕ) : ℤ := if c.kd k = 3 then ν k else 0

/-- `ν` on the boundary. -/
def fb (c : Cert) (ν : ℕ → ℤ) (k : ℕ) : ℤ := if k < c.nb then ν k else 0

/-- A label's form over the free labels at `ν`. -/
def e1 (c : Cert) (ν : ℕ → ℤ) (x : ℕ) : ℤ :=
  lv (if c.isX x = true then c.fx ν else c.fz ν) (c.V x)

theorem row_zero (c : Cert) (ν : ℕ → ℤ) (L : List ℕ) (hL : c.homo L = true) (r : LF)
    (hr : ∀ p ∈ r, p.1 ∈ L) (h : ∀ π, (c.md : ℤ) ∣ lv (fun x => lv π (c.V x)) r) :
    (c.md : ℤ) ∣ lv (c.e1 ν) r := by
  cases L with
  | nil => simp [homo] at hL
  | cons x xs =>
    simp only [homo, ifK_eq, allK_eq, notK_eq] at hL
    cases hx : c.isX x
    · rw [hx, Bool.cond_false, List.all_eq_true] at hL
      refine (lv_congr _ _ _ fun p hp => ?_) ▸ h (c.fz ν)
      have : c.isX p.1 = false := by
        rcases List.mem_cons.1 (hr p hp) with e | e
        · rw [e, hx]
        · simpa using hL _ e
      simp [e1, this]
    · rw [hx, Bool.cond_true, List.all_eq_true] at hL
      refine (lv_congr _ _ _ fun p hp => ?_) ▸ h (c.fx ν)
      have : c.isX p.1 = true := by
        rcases List.mem_cons.1 (hr p hp) with e | e
        · rw [e, hx]
        · exact hL _ e
      simp [e1, this]

theorem rowsZ_mem (L : List ℕ) (r : LF) (h : r ∈ rowsZ L) : ∀ p ∈ r, p.1 ∈ L := by
  cases L with
  | nil => simp [rowsZ] at h
  | cons x xs =>
    simp only [rowsZ, List.mem_map] at h
    obtain ⟨y, hy, rfl⟩ := h
    simp [hy]

theorem rowX_mem (os is : List ℕ) : ∀ p ∈ rowX os is, p.1 ∈ os ++ is := by
  intro p hp
  simp only [rowX, List.mem_append, List.mem_map] at hp ⊢
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact .inl hx
  · exact .inr hx

/-- What `nodeB` gives at a node. -/
structure NodeOK (c : Cert) (ν : ℕ → ℤ) (n : Node) : Prop where
  dim : n.dim = 0
  ph : n.ph = 0
  sh : shape n = true
  labs : ∀ l ∈ n.outs ++ n.ins, c.inL l = true
  rows : ∀ r ∈ nrows n, (∀ p ∈ r, c.inL p.1 = true) ∧ (c.md : ℤ) ∣ lv (c.e1 ν) r
  four : isF n = true → c.inL (c.xe n) = true ∧ c.inL (c.ze n) = true ∧
    c.isX (c.xe n) = true ∧ c.isX (c.ze n) = false ∧ phn ν n = ν (c.xe n) * ν (c.ze n)
  zero : isF n = false → phn ν n = 0

theorem nodeB_ok (c : Cert) (ν : ℕ → ℤ) (i : ℕ) (h : c.nodeB i = true) : c.NodeOK ν (c.nd i) := by
  unfold nodeB at h
  generalize c.nd i = n at h
  obtain ⟨k, os, is, dm, ph⟩ := n
  simp only [andK_eq, allK_eq, appK_eq, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h3', h5⟩ := h
  have h4 : ∀ l ∈ os ++ is, c.inL l = true := fun l hl =>
    (List.mem_append.1 hl).elim (h3 l) (h3' l)
  have mk : ∀ L r, c.homo L = true → (∀ l ∈ L, c.inL l = true) → (∀ p ∈ r, p.1 ∈ L) →
      (∀ π, (c.md : ℤ) ∣ lv (fun x => lv π (c.V x)) r) →
        (∀ p ∈ r, c.inL p.1 = true) ∧ (c.md : ℤ) ∣ lv (c.e1 ν) r :=
    fun L r a b e f => ⟨fun p hp => b _ (e p hp), c.row_zero ν L a r e f⟩
  cases k <;> try exact absurd h5 Bool.false_ne_true
  · simp only [zxf, Bool.and_eq_true] at h5
    have hs : os ++ is ≠ [] := fun e => by rw [e] at h5; exact absurd h5.1 Bool.false_ne_true
    refine ⟨h1, h2, by simpa [shape] using hs, h4, fun r hr => ?_, by simp [isF, zxf], fun _ => rfl⟩
    refine mk _ r h5.1 h4 (rowsZ_mem _ r hr) fun π => ?_
    simp only [nrows] at hr
    cases hL : os ++ is with
    | nil => exact absurd hL hs
    | cons x xs =>
      rw [hL] at hr h5
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      have := eqV_ok _ _ _ (List.all_eq_true.1 h5.2 y hy) π
      simp only [lv_cons, lv_nil]
      convert this using 1
      ring
  · simp only [zxf, Bool.and_eq_true] at h5
    refine ⟨h1, h2, rfl, h4, fun r hr => ?_, by simp [isF, zxf], fun _ => rfl⟩
    obtain rfl : r = rowX os is := by simpa [nrows] using hr
    refine mk _ _ h5.1 h4 (rowX_mem os is) fun π => ?_
    rw [lv_rowX, ← lv_sumF, ← lv_sumF]
    exact eqV_ok _ _ _ h5.2 π
  · simp only [zxf, Bool.and_eq_true] at h5
    match os, is, h5 with
    | [a], [b], h5 =>
      refine ⟨h1, h2, rfl, h4, by simp [nrows], fun _ => ?_, by simp [isF, zxf]⟩
      have ha := h4 a (by simp)
      have hb := h4 b (by simp)
      have h5 := h5.2
      simp only [ifK_eq, notK_eq, hdK] at h5
      cases hx : c.isX a <;> cases hy : c.isX b <;>
        simp_all [xe, ze, phn, hdK, ifK_eq, mul_comm]

theorem inL_cases (c : Cert) (l : ℕ) (h : c.inL l = true) :
    l < c.nb ∨ (c.off ≤ l ∧ l < c.off + c.W) := by
  simpa [inL, inI, orK_eq, andK_eq, Nat.blt_eq, Nat.ble_eq] using h

theorem isX_of1 (c : Cert) (l : ℕ) (h : c.kd l = 1) : c.isX l = true := by simp [isX, h]

theorem isX_of3 (c : Cert) (l : ℕ) (h : c.kd l = 3) : c.isX l = false := by
  unfold isX; rw [h]; rfl

theorem e1_free (c : Cert) (ν : ℕ → ℤ) (l : ℕ) (hk : c.kd l = 1 ∨ c.kd l = 3)
    (h : c.V l = [(l, 1)]) : c.e1 ν l = ν l := by
  unfold e1
  rcases hk with hk | hk
  · simp [c.isX_of1 l hk, h, fx, hk]
  · simp [c.isX_of3 l hk, h, fz, hk]

variable {c : Cert} {N : Net}

theorem OK.nodeOK (h : c.OK N) (ν : ℕ → ℤ) (i : ℕ) (hi : i < c.m) : c.NodeOK ν (c.nd i) :=
  c.nodeB_ok ν i (allR_ok _ _ _ h.node i (Nat.zero_le _) (by omega))

theorem OK.free (h : c.OK N) (l : ℕ) (hl : c.inL l = true) :
    ((c.kd l = 1 ∨ c.kd l = 3) ∧ c.V l = [(l, 1)]) ∨ ((c.kd l ≠ 1 ∧ c.kd l ≠ 3) ∧ c.off ≤ l ∧
      (c.cf = 0 → c.df l < c.m ∧
        ∃ r ∈ nrows (c.nd (c.df l)), defB c.rk (c.rk l) l false r = true)) := by
  rcases c.inL_cases l hl with hl | hl
  · have hb := allR_ok _ _ _ h.bn l (Nat.zero_le _) (by omega)
    simp only [bndB, andK_eq, Bool.and_eq_true, Nat.beq_eq] at hb
    exact .inl ⟨.inr hb.1, eqF_ok _ _ hb.2.1⟩
  · have hb := allR_ok _ _ _ h.lab l hl.1 hl.2
    simp only [labB, ifK_eq] at hb
    cases h1 : Nat.beq (c.kd l) 1
    · rw [h1, Bool.cond_false] at hb
      cases h3 : Nat.beq (c.kd l) 3
      · refine .inr ⟨⟨fun e => by simp [e] at h1, fun e => by simp [e] at h3⟩, hl.1, fun hf => ?_⟩
        rw [h3, Bool.cond_false, hf] at hb
        have hb : andK (Nat.blt (c.df l) c.m) (defN c.rk (c.rk l) l (c.nd (c.df l))) = true := hb
        rw [andK_eq, Bool.and_eq_true, Nat.blt_eq] at hb
        exact ⟨hb.1, defN_ok _ _ _ _ hb.2⟩
      · rw [h3, Bool.cond_true, andK_eq, Bool.and_eq_true] at hb
        exact .inl ⟨.inr (Nat.eq_of_beq_eq_true h3), eqF_ok _ _ hb.1⟩
    · rw [h1, Bool.cond_true, andK_eq, Bool.and_eq_true] at hb
      exact .inl ⟨.inl (Nat.eq_of_beq_eq_true h1), eqF_ok _ _ hb.1⟩

/-- Every label passes `comB` when `cf ≠ 0`. -/
theorem OK.comb (h : c.OK N) (hf : c.cf ≠ 0) (l : ℕ) (hl : c.inL l = true) : c.comB l = true := by
  obtain ⟨h1, h2⟩ := h.com.resolve_left hf
  rcases c.inL_cases l hl with hl | hl
  · exact allR_ok _ _ _ h2 l (Nat.zero_le _) (by omega)
  · exact allR_ok _ _ _ h1 l hl.1 hl.2

/-- Where every row holds, each label has the value of its form. -/
theorem OK.forms (h : c.OK N) (d : ℤ) (hm : d ∣ (c.md : ℤ)) (ν : ℕ → ℤ)
    (hr : ∀ i < c.m, ∀ r ∈ nrows (c.nd i), d ∣ lv ν r) :
    ∀ l, c.inL l = true → d ∣ ν l - c.e1 ν l := by
  have hz : ∀ i < c.m, ∀ r ∈ nrows (c.nd i), d ∣ lv (fun l => ν l - c.e1 ν l) r := by
    intro i hi r hrm
    rw [lv_sub]
    exact dvd_sub (hr _ hi r hrm) (hm.trans ((h.nodeOK ν _ hi).rows r hrm).2)
  by_cases hf : c.cf = 0
  · refine solve d (fun l => ν l - c.e1 ν l) (fun l => c.inL l = true) c.rk fun l hl => ?_
    rcases h.free l hl with ⟨hk, hV⟩ | ⟨-, -, hd⟩
    · left; rw [c.e1_free ν l hk hV]; simp
    · obtain ⟨hd, r, hrm, hb⟩ := hd hf
      exact .inr ⟨r, ((h.nodeOK ν _ hd).rows r hrm).1, hz _ hd r hrm, hb⟩
  · have key : ∀ l, c.inL l = true →
        ((c.kd l = 1 ∨ c.kd l = 3) ∧ (c.c1 l).cb ≠ 1 ∧ (c.c1 l).A = []) ∨
        c.df l < c.m ∧ keyB c.c1 c.inL (c.c1 l).A = true ∧
          (((c.c1 l).cb = 1 ∧ (c.c1 l).A = [(l, 1)] ∧
            rowA c.md (fun x => (c.c1 x).A) (c.c1 l).ly (c.c1 l).P (c.nd (c.df l)) = true ∧
              combB c.md c.c1 c.inL l = true) ∨
          ((c.c1 l).cb ≠ 1 ∧ ∃ r ∈ nrows (c.nd (c.df l)), defB c.rk (c.rk l) l false r = true ∧
            ∀ π, (c.md : ℤ) ∣ lv (fun x => lv π (c.c1 x).A) r)) := by
      intro l hl
      have hb := h.comb hf l hl
      simp only [comB, andK_eq, Bool.and_eq_true] at hb
      have hb := hb.1
      simp only [com1, ifK_eq, orK_eq, andK_eq] at hb
      cases hk : (Nat.beq (c.kd l) 1 || Nat.beq (c.kd l) 3)
      · rw [hk, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at hb
        refine .inr ⟨hb.1, hb.2.1, ?_⟩
        have hb := hb.2.2
        cases hc : Nat.beq (c.c1 l).cb 1
        · rw [hc, Bool.cond_false, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
          refine .inr ⟨fun e => by simp [e] at hc, ?_⟩
          rcases hb with ⟨hn, ha⟩ | ⟨hn, ha⟩
          · obtain ⟨r, hr, hb⟩ := defN_ok _ _ _ _ hn
            exact ⟨r, hr, hb, fun π => rowsA_ok _ _ _ ha π r hr⟩
          · obtain ⟨h1, h2⟩ := rowA_ok _ _ _ _ _ ha
            exact ⟨_, h1, defA_ok _ _ _ _ _ hn, fun π => by simpa using h2 π⟩
        · rw [hc, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at hb
          exact .inl ⟨Nat.eq_of_beq_eq_true hc, eqF_ok _ _ hb.1, hb.2⟩
      · rw [hk, Bool.cond_true] at hb
        simp only [Bool.or_eq_true, Nat.beq_eq] at hk
        rw [notK_eq, Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact .inl ⟨hk, fun e => by simp [e] at hb, eqF_ok _ _ hb.2⟩
    refine solveC d (fun l => ν l - c.e1 ν l) (fun l => c.inL l = true) c.rk c.c1
      (fun l hl => ?_) (fun l hl => ?_) fun l hl hc => ?_
    · rcases key l hl with ⟨-, -, ha⟩ | ⟨-, ha, -⟩
      · simp [ha]
      · exact keyB_ok _ _ _ ha
    · rcases key l hl with ⟨hk, -, ha⟩ | ⟨hd, -, ⟨-, ha, -⟩ | ⟨-, r, hrm, hb, ha⟩⟩
      · rcases h.free l hl with ⟨-, hV⟩ | ⟨hk', -⟩
        · exact .inl ⟨by rw [c.e1_free ν l hk hV]; simp, ha⟩
        · exact absurd hk (by simpa using hk')
      · exact .inr (.inl ha)
      · exact .inr (.inr ⟨r, ((h.nodeOK ν _ hd).rows r hrm).1, hz _ hd r hrm,
          hm.trans (ha _), hb⟩)
    · rcases key l hl with ⟨-, hn, -⟩ | ⟨hd, -, ⟨-, -, hp, hq⟩ | ⟨hn, -⟩⟩
      · exact absurd hc hn
      · obtain ⟨hrm, hp⟩ := rowA_ok _ _ _ _ _ hp
        obtain ⟨h1, h2⟩ := combB_ok _ _ _ _ hq
        exact ⟨⟨_, ((h.nodeOK ν _ hd).rows _ hrm).1, hz _ hd _ hrm, hm.trans (hp _)⟩, h1,
          hm.trans (h2 _)⟩
      · exact absurd hc hn

/-- Where each label has the value of its form, every row holds. -/
theorem OK.rows (h : c.OK N) (d : ℤ) (hm : d ∣ (c.md : ℤ)) (ν : ℕ → ℤ)
    (hl : ∀ l, c.inL l = true → d ∣ ν l - c.e1 ν l) :
    ∀ i < c.m, ∀ r ∈ nrows (c.nd i), d ∣ lv ν r := by
  intro i hi r hr
  obtain ⟨h1, h2⟩ := (h.nodeOK ν i hi).rows r hr
  have := lv_dvd d (fun l => ν l - c.e1 ν l) r fun p hp => hl _ (h1 p hp)
  rw [lv_sub] at this
  simpa using dvd_add this (hm.trans h2)

/-- The summed labels. -/
def I (c : Cert) : List ℕ := (List.range c.W).map (c.off + ·)

/-- The free x-labels. -/
def U (c : Cert) : List ℕ := c.I.filter fun l => decide (c.kd l = 1)

/-- The free summed z-labels. -/
def Z (c : Cert) : List ℕ := c.I.filter fun l => decide (c.kd l = 3)

/-- The solved labels. -/
def S (c : Cert) : List ℕ := c.I.filter fun l => !decide (c.kd l = 1) && !decide (c.kd l = 3)

theorem mem_I (l : ℕ) : l ∈ c.I ↔ c.off ≤ l ∧ l < c.off + c.W := by
  simp only [I, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, ha, e⟩ => by omega, fun h => ⟨l - c.off, by omega, by omega⟩⟩

theorem nodup_I : c.I.Nodup :=
  List.Nodup.map (fun a b h => by simpa using h) List.nodup_range

theorem I_perm : c.I.Perm (c.Z ++ (c.U ++ c.S)) := by
  have h1 := (List.filter_append_perm (fun l => decide (c.kd l = 3)) c.I).symm
  refine h1.trans (List.Perm.append_left _ ?_)
  have h2 := (List.filter_append_perm (fun l => decide (c.kd l = 1))
    (c.I.filter fun l => !decide (c.kd l = 3))).symm
  refine h2.trans (List.Perm.of_eq ?_)
  rw [List.filter_filter, List.filter_filter]
  congr 1
  refine List.filter_congr fun l _ => ?_
  by_cases h : c.kd l = 1 <;> simp [h]

theorem flat_sum {α β : Type} (f : α → List β) (g : β → ℤ) : ∀ l : List α,
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by simp [flat_sum f g l]

theorem sum_dvd {α : Type} (d : ℤ) (f g : α → ℤ) : ∀ l : List α, (∀ a ∈ l, d ∣ f a - g a) →
    d ∣ (l.map f).sum - (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_dvd d f g l fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    have := dvd_add h1 h2
    rwa [show f a - g a + ((l.map f).sum - (l.map g).sum) =
      f a + (l.map f).sum - (g a + (l.map g).sum) by ring] at this

theorem len_flat {α β : Type} (f : α → List β) : ∀ l : List α,
    (l.flatMap f).length = (l.map fun a => (f a).length).sum
  | [] => rfl
  | a :: l => by simp [len_flat f l]

theorem uB_ok (u : ℕ) (h : c.uB u = true) :
    ((c.tu u).map (·.1)).Nodup ∧ (∀ p ∈ c.tu u, p.1 < c.m ∧ isF (c.nd p.1) = true ∧
      (u, p.2) ∈ c.V (c.xe (c.nd p.1))) ∧
    (∀ π, (c.md : ℤ) ∣ lv (fun i => lv π (c.V (c.ze (c.nd i)))) (c.tu u) - lv π (c.R u)) ∧
    (∀ p ∈ c.R u, c.kd p.1 = 3 ∧ c.inL p.1 = true) ∧
    ∀ π, (c.md : ℤ) ∣ lv (fun x => lv π (c.C x)) (c.R u) := by
  unfold uB at h
  simp only [andK_eq, allK_eq, anyK_eq, beqZ_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq,
    Nat.blt_eq, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨DBridge.incrL_ok _ h1, fun p hp => ?_, fun π => ?_, h4, fun π => ?_⟩
  · obtain ⟨a, b, q, hq, e1, e2⟩ := h2 p hp
    exact ⟨a, b, by rw [← e1, ← e2]; exact hq⟩
  · have := eqM_ok _ _ _ h3 π
    rwa [lv_subst] at this
  · have := eqM_ok _ _ _ h5 π
    rwa [lv_subst, lv_nil, sub_zero] at this

theorem OK.u (h : c.OK N) (u : ℕ) (hu : u ∈ c.U) : c.uB u = true := by
  obtain ⟨hI, hk⟩ := List.mem_filter.1 hu
  rw [mem_I] at hI
  have hk : c.kd u = 1 := by simpa using hk
  have hb := allR_ok _ _ _ h.lab u hI.1 hI.2
  simp only [labB, hk, ifK_eq, andK_eq] at hb
  exact (Bool.and_eq_true _ _ ▸ hb).2

/-- Where each label has the value of its form, the phase is the sum of `u * R u`. -/
theorem OK.phase (h : c.OK N) (d : ℤ) (hm : d ∣ (c.md : ℤ)) (ν : ℕ → ℤ)
    (hl : ∀ l, c.inL l = true → d ∣ ν l - c.e1 ν l) :
    d ∣ ((List.range' 0 c.m).map fun i => phn ν (c.nd i)).sum -
      (c.U.map fun u => ν u * lv (c.fz ν) (c.R u)).sum := by
  set A : List (ℕ × ℕ × ℤ) := (List.range' 0 c.m).flatMap fun i =>
    if isF (c.nd i) = true then (c.V (c.xe (c.nd i))).map fun q => (i, q.1, q.2) else [] with hA
  set B : List (ℕ × ℕ × ℤ) := c.U.flatMap fun u => (c.tu u).map fun p => (p.1, u, p.2) with hB
  have hBn : B.Nodup := by
    rw [hB, List.nodup_flatMap]
    refine ⟨fun u hu => ?_, ?_⟩
    · have := (uB_ok u (h.u u hu)).1
      exact List.Nodup.of_map (fun t : ℕ × ℕ × ℤ => t.1) (by rwa [List.map_map])
    · have hU : c.U.Nodup := nodup_I.filter _
      refine hU.imp fun {a b} hab => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨p, _, rfl⟩ ⟨q, _, e⟩
      simp only [Prod.mk.injEq] at e
      exact hab e.2.1.symm
  have hBA : B ⊆ A := by
    intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2, h3⟩ := (uB_ok u (h.u u hu)).2.1 p hp
    refine List.mem_flatMap.2 ⟨p.1, by simpa using h1, ?_⟩
    rw [ite_eq_left h2]
    exact List.mem_map.2 ⟨_, h3, rfl⟩
  have hlen : A.length ≤ B.length := by
    have e1 : A.length = nsum c.cA c.m 0 := by
      rw [hA, len_flat, nsum_eq]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [cA, ifK_eq, lenK_eq]
      cases isF (c.nd i) <;> simp
    have e2 : B.length = nsum c.cB c.W c.off := by
      rw [hB, len_flat, nsum_eq]
      have : List.range' c.off c.W = c.I := by
        rw [I, List.range'_eq_map_range]
      rw [this, U]
      generalize c.I = l
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_map] at ih ⊢
        by_cases hx : c.kd x = 1
        · simp only [hx, decide_true, ite_true, List.map_cons, List.sum_cons, ih]
          simp [cB, ifK_eq, lenK_eq, hx]
        · have : Nat.beq (c.kd x) 1 = false := by
            rw [← Bool.not_eq_true, Nat.beq_eq]; exact hx
          simp only [hx, decide_false, Bool.false_eq_true, ite_false, ih]
          simp [cB, ifK_eq, this]
    rw [e1, e2, h.cnt]
  have hp : B.Perm A := (hBn.subperm hBA).perm_of_length_le hlen
  set g : ℕ → ℤ := fun i => lv (c.fz ν) (c.V (c.ze (c.nd i)))
  set t : ℕ × ℕ × ℤ → ℤ := fun q => q.2.2 * c.fx ν q.2.1 * g q.1
  have hsum := (hp.map t).sum_eq
  rw [hB, hA, flat_sum, flat_sum] at hsum
  have eB : d ∣ (c.U.map fun u => (((c.tu u).map fun p => (p.1, u, p.2)).map t).sum).sum -
      (c.U.map fun u => ν u * lv (c.fz ν) (c.R u)).sum := by
    refine sum_dvd d _ _ _ fun u hu => ?_
    have hk : c.kd u = 1 := by simpa using (List.mem_filter.1 hu).2
    have e : (((c.tu u).map fun p => (p.1, u, p.2)).map t).sum = ν u * lv g (c.tu u) := by
      generalize c.tu u = L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [lv_cons, mul_add, ← ih]
        simp only [List.map_cons, List.sum_cons, t, fx, hk, ite_true, g]
        ring
    rw [e, ← mul_sub]
    exact (hm.trans ((uB_ok u (h.u u hu)).2.2.1 (c.fz ν))).mul_left _
  rw [hsum] at eB
  refine (dvd_iff_dvd_of_dvd_sub ?_).2 eB
  rw [sub_sub_sub_cancel_right]
  refine sum_dvd d _ _ _ fun i hi => ?_
  have hi : i < c.m := by simpa using hi
  have hn := h.nodeOK ν i hi
  cases hF : isF (c.nd i)
  · simp [hn.zero hF]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hn.four hF
    have e : (((c.V (c.xe (c.nd i))).map fun q => (i, q.1, q.2)).map t).sum =
        c.e1 ν (c.xe (c.nd i)) * c.e1 ν (c.ze (c.nd i)) := by
      unfold e1
      rw [h3, h4]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      generalize c.V (c.xe (c.nd i)) = L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [lv_cons, add_mul, ← ih]
        simp only [List.map_cons, List.sum_cons, t, g]
    rw [ite_eq_left rfl, e, h5]
    have k1 := hl _ h1
    have k2 := hl _ h2
    have := dvd_add (k1.mul_right (ν (c.ze (c.nd i)))) (k2.mul_left (c.e1 ν (c.xe (c.nd i))))
    convert this using 1
    ring

/-- The rows of the free x-labels hold where the free z-labels and the boundary have the values
of their forms over the boundary. -/
theorem OK.second (h : c.OK N) (d : ℤ) (hm : d ∣ (c.md : ℤ)) (ν : ℕ → ℤ) :
    (∀ u ∈ c.U, d ∣ lv (c.fz ν) (c.R u)) ↔
      ∀ l, c.inL l = true → c.kd l = 3 → d ∣ ν l - lv (c.fb ν) (c.C l) := by
  have hR : ∀ u ∈ c.U,
      d ∣ lv (fun l => ν l - lv (c.fb ν) (c.C l)) (c.R u) - lv (c.fz ν) (c.R u) := by
    intro u hu
    obtain ⟨-, -, -, h1, h2⟩ := uB_ok u (h.u u hu)
    have e : lv ν (c.R u) = lv (c.fz ν) (c.R u) :=
      lv_congr _ _ _ fun p hp => by simp [fz, (h1 p hp).1]
    rw [lv_sub, e, sub_sub_cancel_left, dvd_neg]
    exact hm.trans (h2 (c.fb ν))
  constructor
  · intro hu
    by_cases hf : c.cf = 0
    · have := solve d (fun l => ν l - lv (c.fb ν) (c.C l)) (fun l => c.inL l = true ∧ c.kd l = 3)
        c.rk2 fun l hl => ?_
      · exact fun l h1 h2 => this l ⟨h1, h2⟩
      · have key : c.zB l = true → ∃ r : LF, (∀ p ∈ r, c.inL p.1 = true ∧ c.kd p.1 = 3) ∧
            d ∣ lv (fun l => ν l - lv (c.fb ν) (c.C l)) r ∧
              defB c.rk2 (c.rk2 l) l false r = true := by
          intro hz
          rw [zB, hf] at hz
          have hz : andK (c.inI (c.du l)) (andK (Nat.beq (c.kd (c.du l)) 1)
            (defK c.rk2 (c.rk2 l) l (c.R (c.du l)) false)) = true := hz
          simp only [andK_eq, defK_eq, Bool.and_eq_true, Nat.beq_eq, inI, Nat.ble_eq,
            Nat.blt_eq] at hz
          have hU : c.du l ∈ c.U := List.mem_filter.2 ⟨(mem_I _).2 hz.1, by simpa using hz.2.1⟩
          obtain ⟨-, -, -, h1, -⟩ := uB_ok _ (h.u _ hU)
          exact ⟨c.R (c.du l), fun p hp => (h1 p hp).symm,
            (dvd_iff_dvd_of_dvd_sub (hR _ hU)).2 (hu _ hU), hz.2.2⟩
        rcases c.inL_cases l hl.1 with hb | hb
        · have hb' := allR_ok _ _ _ h.bn l (Nat.zero_le _) (by omega)
          simp only [bndB, andK_eq, orK_eq, Bool.and_eq_true, Bool.or_eq_true] at hb'
          rcases hb'.2.2 with hc | hz
          · left; rw [eqF_ok _ _ hc]; simp [fb, hb]
          · exact .inr (key hz)
        · have hb' := allR_ok _ _ _ h.lab l hb.1 hb.2
          simp only [labB, hl.2, ifK_eq, andK_eq] at hb'
          exact .inr (key (Bool.and_eq_true _ _ ▸ hb').2)
    · have key : ∀ l, c.inL l = true ∧ c.kd l = 3 →
          ((c.c2 l).cb ≠ 1 ∧ (c.c2 l).A = [] ∧ l < c.nb ∧ c.C l = [(l, 1)]) ∨
          (c.du l ∈ c.U ∧ keyB c.c2 c.isZ (c.c2 l).A = true ∧
            (((c.c2 l).cb = 1 ∧ (c.c2 l).A = [(l, 1)] ∧
              eqM c.md (subst (fun x => (c.c2 x).A) (c.R (c.du l))) (c.c2 l).P = true ∧
                combB c.md c.c2 c.isZ l = true) ∨
            ((c.c2 l).cb ≠ 1 ∧ defB c.rk2 (c.rk2 l) l false (c.R (c.du l)) = true ∧
              eqM c.md (subst (fun x => (c.c2 x).A) (c.R (c.du l))) [] = true))) := by
        intro l hl
        have hb := h.comb hf l hl.1
        simp only [comB, andK_eq, ifK_eq, hl.2, Bool.and_eq_true] at hb
        have hb : c.com2 l = true := hb.2
        simp only [com2, ifK_eq, orK_eq, andK_eq, notK_eq, defK_eq, Bool.or_eq_true,
          Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, inI, Nat.ble_eq] at hb
        rcases hb with ⟨h0, h1, h2, h3⟩ | ⟨h1, h2, h3, hb⟩
        · exact .inl ⟨fun e => by simp [e] at h0, eqF_ok _ _ h1, h2, eqF_ok _ _ h3⟩
        · refine .inr ⟨List.mem_filter.2 ⟨(mem_I _).2 h1, by simpa using h2⟩, h3, ?_⟩
          cases hc : Nat.beq (c.c2 l).cb 1
          · rw [hc, Bool.cond_false, Bool.and_eq_true] at hb
            exact .inr ⟨fun e => by simp [e] at hc, hb⟩
          · rw [hc, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at hb
            exact .inl ⟨Nat.eq_of_beq_eq_true hc, eqF_ok _ _ hb.1, hb.2⟩
      have hZ : ∀ x, c.isZ x = true → c.inL x = true ∧ c.kd x = 3 := fun x hx => by
        simp only [isZ, andK_eq, Bool.and_eq_true, Nat.beq_eq] at hx
        exact hx.symm
      have hrow : ∀ u ∈ c.U, (∀ p ∈ c.R u, c.inL p.1 = true ∧ c.kd p.1 = 3) ∧
          d ∣ lv (fun l => ν l - lv (c.fb ν) (c.C l)) (c.R u) := fun u hU =>
        ⟨fun p hp => ((uB_ok u (h.u u hU)).2.2.2.1 p hp).symm,
          (dvd_iff_dvd_of_dvd_sub (hR _ hU)).2 (hu _ hU)⟩
      have := solveC d (fun l => ν l - lv (c.fb ν) (c.C l))
        (fun l => c.inL l = true ∧ c.kd l = 3) c.rk2 c.c2
        (fun l hl => ?_) (fun l hl => ?_) fun l hl hc => ?_
      · exact fun l h1 h2 => this l ⟨h1, h2⟩
      · rcases key l hl with ⟨-, ha, -⟩ | ⟨-, ha, -⟩
        · simp [ha]
        · exact fun p hp => ⟨hZ _ (keyB_ok _ _ _ ha p hp).1, (keyB_ok _ _ _ ha p hp).2⟩
      · rcases key l hl with ⟨-, ha, hb, hc⟩ | ⟨hU, -, ⟨-, ha, -⟩ | ⟨-, hd, ha⟩⟩
        · exact .inl ⟨by rw [hc]; simp [fb, hb], ha⟩
        · exact .inr (.inl ha)
        · refine .inr (.inr ⟨_, (hrow _ hU).1, (hrow _ hU).2, hm.trans ?_, hd⟩)
          have := eqM_ok _ _ _ ha fun l => ν l - lv (c.fb ν) (c.C l)
          rwa [lv_subst, lv_nil, sub_zero] at this
      · rcases key l hl with ⟨hn, -⟩ | ⟨hU, -, ⟨-, -, hp, hq⟩ | ⟨hn, -⟩⟩
        · exact absurd hc hn
        · obtain ⟨h1, h2⟩ := combB_ok _ _ _ _ hq
          have := eqM_ok _ _ _ hp fun l => ν l - lv (c.fb ν) (c.C l)
          rw [lv_subst] at this
          exact ⟨⟨_, (hrow _ hU).1, (hrow _ hU).2, hm.trans this⟩,
            fun p hp => ⟨hZ _ (h1 p hp).1, (h1 p hp).2⟩, hm.trans (h2 _)⟩
        · exact absurd hc hn
  · intro hl u hu
    refine (dvd_iff_dvd_of_dvd_sub (hR u hu)).1 ?_
    exact lv_dvd _ _ _ fun p hp => hl _ ((uB_ok u (h.u u hu)).2.2.2.1 p hp).2
      ((uB_ok u (h.u u hu)).2.2.2.1 p hp).1

/-- The boundary equations at `σ`. -/
def BC (c : Cert) (d : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ l < c.nb, (d : ℤ) ∣ (σ l : ℤ) - lv (c.fb fun x => (σ x : ℤ)) (c.C l)

theorem mem_S (l : ℕ) : l ∈ c.S ↔ (c.off ≤ l ∧ l < c.off + c.W) ∧ c.kd l ≠ 1 ∧ c.kd l ≠ 3 := by
  simp [S, List.mem_filter, mem_I]

theorem mem_U (l : ℕ) : l ∈ c.U ↔ (c.off ≤ l ∧ l < c.off + c.W) ∧ c.kd l = 1 := by
  simp [U, List.mem_filter, mem_I]

theorem mem_Z (l : ℕ) : l ∈ c.Z ↔ (c.off ≤ l ∧ l < c.off + c.W) ∧ c.kd l = 3 := by
  simp [Z, List.mem_filter, mem_I]

theorem inL_iff (l : ℕ) : c.inL l = true ↔ l < c.nb ∨ (c.off ≤ l ∧ l < c.off + c.W) := by
  simp [inL, inI, orK_eq, andK_eq, Nat.blt_eq, Nat.ble_eq]

theorem emod_val (d : ℕ) (hd : 0 < d) (z : ℤ) :
    (z % d).toNat < d ∧ (d : ℤ) ∣ (((z % d).toNat : ℕ) : ℤ) - z := by
  have h0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have h1 : z % (d : ℤ) < d := Int.emod_lt_of_pos _ (by exact_mod_cast hd)
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  exact Int.dvd_sub_self_of_emod_eq rfl

/-- The sum over the solved labels: the character of `∑ u * R u`. -/
theorem OK.sumS (h : c.OK N) (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d)
    (hP : ∀ k, E.phase 0 k = 0) (hL : ∀ l, labDim E l = d) (hm : (d : ℤ) ∣ (c.md : ℤ))
    (τ : ℕ → ℕ)
    (hτ : ∀ l, c.inL l = true → l ∉ c.S → τ l < d) :
    sumOver (labDim E) c.S (prodVal E N.nodes) τ =
      rt d ^ nsum (fun i => pw (c.nd i)) c.m 0 * (rt d)⁻¹ ^ nsum (fun i => qw (c.nd i)) c.m 0 *
        om d ^ (c.U.map fun u => (τ u : ℤ) * lv (c.fz fun x => (τ x : ℤ)) (c.R u)).sum := by
  have hmem : ∀ n ∈ N.nodes, ∃ i < c.m, c.nd i = n := by
    intro n hn
    rw [h.nodes] at hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact ⟨i, by simpa using hi, rfl⟩
  have hprod : ∀ τ' : ℕ → ℕ, (∀ l, c.inL l = true → τ' l < d) → prodVal E N.nodes τ' =
      rt d ^ nsum (fun i => pw (c.nd i)) c.m 0 * (rt d)⁻¹ ^ nsum (fun i => qw (c.nd i)) c.m 0 *
      (if ∀ n ∈ N.nodes, ∀ r ∈ nrows n, (d : ℤ) ∣ lv (fun x => (τ' x : ℤ)) r then 1 else 0) *
        om d ^ ((List.range' 0 c.m).map fun i => phn (fun x => (τ' x : ℤ)) (c.nd i)).sum := by
    intro τ' hr
    rw [prod_lin E d hd hE hP τ' N.nodes fun n hn => ?_, nsum_eq, nsum_eq]
    · rw [h.nodes, List.map_map, List.map_map, List.map_map]; rfl
    · obtain ⟨i, hi, rfl⟩ := hmem n hn
      have := h.nodeOK (fun x => (τ' x : ℤ)) i hi
      exact ⟨this.dim, this.ph, this.sh, fun l hl => hr l (this.labs l hl)⟩
  set ν : ℕ → ℤ := fun x => (τ x : ℤ) with hν
  set τ0 : ℕ → ℕ := fun x => if x ∈ c.S then ((c.e1 ν x) % d).toNat else τ x with hτ0
  have hfree : ∀ τ' : ℕ → ℕ, (∀ x ∉ c.S, τ' x = τ x) →
      c.fx (fun x => (τ' x : ℤ)) = c.fx ν ∧ c.fz (fun x => (τ' x : ℤ)) = c.fz ν ∧
        c.e1 (fun x => (τ' x : ℤ)) = c.e1 ν := by
    intro τ' h'
    have a1 : c.fx (fun x => (τ' x : ℤ)) = c.fx ν := by
      funext k; unfold fx
      split_ifs with hk
      · show (τ' k : ℤ) = τ k
        rw [h' k fun hs => ((mem_S k).1 hs).2.1 hk]
      · rfl
    have a2 : c.fz (fun x => (τ' x : ℤ)) = c.fz ν := by
      funext k; unfold fz
      split_ifs with hk
      · show (τ' k : ℤ) = τ k
        rw [h' k fun hs => ((mem_S k).1 hs).2.2 hk]
      · rfl
    exact ⟨a1, a2, by funext x; unfold e1; rw [a1, a2]⟩
  have h0 : ∀ x ∉ c.S, τ0 x = τ x := fun x hx => by simp [hτ0, hx]
  have h0r : ∀ l, c.inL l = true → τ0 l < d := by
    intro l hl
    by_cases hs : l ∈ c.S
    · simpa [hτ0, hs] using (emod_val d hd (c.e1 ν l)).1
    · rw [h0 l hs]; exact hτ l hl hs
  have hS : ∀ l ∈ c.S, c.inL l = true := fun l hl => (inL_iff l).2 (.inr ((mem_S l).1 hl).1)
  have h0f : ∀ l, c.inL l = true → (d : ℤ) ∣ (τ0 l : ℤ) - c.e1 (fun x => (τ0 x : ℤ)) l := by
    intro l hl
    rcases h.free l hl with ⟨hk, hV⟩ | ⟨hk, ho, -⟩
    · rw [c.e1_free _ l hk hV]; simp
    · have hs : l ∈ c.S := by
        refine (mem_S l).2 ⟨?_, hk⟩
        rcases (inL_iff l).1 hl with hb | hb
        · have := h.le; omega
        · exact hb
      rw [(hfree τ0 h0).2.2]
      simpa [hτ0, hs] using (emod_val d hd (c.e1 ν l)).2
  have hnd : c.S.Nodup := nodup_I.filter _
  rw [sumOver_at (labDim E) c.S hnd _ τ τ0 h0 (fun l hl => by rw [hL]; exact h0r l (hS l hl)),
    hprod τ0 h0r]
  · have hrows := h.rows d hm (fun x => (τ0 x : ℤ)) h0f
    have hall : ∀ n ∈ N.nodes, ∀ r ∈ nrows n, (d : ℤ) ∣ lv (fun x => (τ0 x : ℤ)) r := by
      intro n hn r hr
      obtain ⟨i, hi, rfl⟩ := hmem n hn
      exact hrows i hi r hr
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one]
    congr 1
    refine om_dvd d hd _ _ ?_
    have := h.phase d hm (fun x => (τ0 x : ℤ)) h0f
    rw [(hfree τ0 h0).2.1] at this
    convert this using 3
    refine List.map_congr_left fun u hu => ?_
    rw [h0 u fun hs => ((mem_S u).1 hs).2.1 ((mem_U u).1 hu).2]
  · intro τ' h1 h2 hne l hl
    have hr' : ∀ l, c.inL l = true → τ' l < d := by
      intro l hl
      by_cases hs : l ∈ c.S
      · have := h2 l hs; rwa [hL] at this
      · rw [h1 l hs]; exact hτ l hl hs
    rw [hprod τ' hr'] at hne
    have hall : ∀ n ∈ N.nodes, ∀ r ∈ nrows n, (d : ℤ) ∣ lv (fun x => (τ' x : ℤ)) r := by
      by_contra hc
      exact hne (by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; ring)
    have hf := h.forms d hm (fun x => (τ' x : ℤ)) (fun i hi r hr => hall _ (by
      rw [h.nodes]; exact List.mem_map.2 ⟨i, by simpa using hi, rfl⟩) r hr) l (hS l hl)
    rw [(hfree τ' h1).2.2] at hf
    have h3 := (emod_val d hd (c.e1 ν l)).2
    have h4 := (emod_val d hd (c.e1 ν l)).1
    have : (d : ℤ) ∣ (τ' l : ℤ) - (((c.e1 ν l) % d).toNat : ℕ) := by
      have := dvd_sub hf h3
      simpa using this
    simpa [hτ0, hl] using (eq_iff_dvd (hr' l (hS l hl)) h4).2 this

/-- The network's entry: a power of `√d` where the boundary equations hold, else zero. -/
theorem OK.eval (h : c.OK N) (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d)
    (hP : ∀ k, E.phase 0 k = 0) (hL : ∀ l, labDim E l = d) (hm : (d : ℤ) ∣ (c.md : ℤ))
    (σ : ℕ → ℕ) (hσ : InRange E N.bnd σ) [Decidable (c.BC d σ)] :
    eval E N σ = rt d ^ nsum (fun i => pw (c.nd i)) c.m 0 *
      (rt d)⁻¹ ^ nsum (fun i => qw (c.nd i)) c.m 0 *
        if c.BC d σ then (d : ℂ) ^ c.U.length else 0 := by
  classical
  set K : ℂ := rt d ^ nsum (fun i => pw (c.nd i)) c.m 0 *
    (rt d)⁻¹ ^ nsum (fun i => qw (c.nd i)) c.m 0
  have hUn : c.U.Nodup := nodup_I.filter _
  have hZn : c.Z.Nodup := nodup_I.filter _
  have hbr : ∀ l < c.nb, σ l < d := fun l hl => by
    have := hσ l (by rw [h.bnd]; simpa using hl)
    rwa [hL] at this
  have hbI : ∀ l < c.nb, l ∉ c.I := fun l hl hi => by
    have := (mem_I l).1 hi; have := h.le; omega
  unfold ArchytasZX.eval
  rw [h.int, sumOver_perm _ (show ((List.range c.W).map (c.off + ·)).Perm _ from I_perm),
    sumOver_append]
  have inner : ∀ τ : ℕ → ℕ, (∀ x ∉ c.Z, τ x = σ x) → (∀ x ∈ c.Z, τ x < labDim E x) →
      sumOver (labDim E) (c.U ++ c.S) (prodVal E N.nodes) τ =
        K * if ∀ u ∈ c.U, (d : ℤ) ∣ lv (c.fz fun x => (τ x : ℤ)) (c.R u)
          then (d : ℂ) ^ c.U.length else 0 := by
    intro τ h1 h2
    rw [sumOver_append]
    have := sum_char (labDim E) d hd (fun u => lv (c.fz fun x => (τ x : ℤ)) (c.R u)) c.U hUn
      (fun u _ => hL u) 0 τ
    rw [zpow_zero, one_mul] at this
    rw [← this, mul_sumOver]
    refine sumOver_congr _ _ _ _ _ fun τ' h3 h4 => ?_
    rw [h.sumS E d hd hE hP hL hm τ' fun l hl hs => ?_]
    · rw [add_zero]
      have : c.fz (fun x => (τ' x : ℤ)) = c.fz fun x => (τ x : ℤ) := by
        funext k; unfold fz
        split_ifs with hk
        · show (τ' k : ℤ) = τ k
          rw [h3 k fun hu => by have := ((mem_U k).1 hu).2; omega]
        · rfl
      rw [this]
    · rcases (inL_iff l).1 hl with hb | hb
      · rw [h3 l fun hu => hbI l hb (List.mem_filter.1 hu).1,
          h1 l fun hz => hbI l hb (List.mem_filter.1 hz).1]
        exact hbr l hb
      · by_cases hk : c.kd l = 1
        · have := h4 l ((mem_U l).2 ⟨hb, hk⟩); rwa [hL] at this
        · have hk3 : c.kd l = 3 := by
            by_contra hk3; exact hs ((mem_S l).2 ⟨hb, hk, hk3⟩)
          rw [h3 l fun hu => hk ((mem_U l).1 hu).2]
          have := h2 l ((mem_Z l).2 ⟨hb, hk3⟩); rwa [hL] at this
  rw [sumOver_congr _ _ _ _ _ inner, ← mul_sumOver]
  congr 1
  have hfb : ∀ τ : ℕ → ℕ, (∀ x ∉ c.Z, τ x = σ x) →
      c.fb (fun x => (τ x : ℤ)) = c.fb fun x => (σ x : ℤ) := by
    intro τ h1; funext k; unfold fb
    split_ifs with hk
    · show (τ k : ℤ) = σ k
      rw [h1 k fun hz => hbI k hk (List.mem_filter.1 hz).1]
    · rfl
  have hkb : ∀ l < c.nb, c.kd l = 3 := fun l hl => by
    have hb := allR_ok _ _ _ h.bn l (Nat.zero_le _) (by omega)
    simp only [bndB, andK_eq, Bool.and_eq_true, Nat.beq_eq] at hb
    simpa using hb.1
  have hBC : ∀ τ : ℕ → ℕ, (∀ x ∉ c.Z, τ x = σ x) →
      (∀ l, c.inL l = true → c.kd l = 3 →
        (d : ℤ) ∣ (τ l : ℤ) - lv (c.fb fun x => (τ x : ℤ)) (c.C l)) → c.BC d σ := by
    intro τ h1 h2 l hl
    have := h2 l ((inL_iff l).2 (.inl hl)) (hkb l hl)
    rwa [hfb τ h1, h1 l fun hz => hbI l hl (List.mem_filter.1 hz).1] at this
  by_cases hB : c.BC d σ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
    set f : ℕ → ℤ := fun x => lv (c.fb fun x => (σ x : ℤ)) (c.C x)
    set τ0 : ℕ → ℕ := fun x => if x ∈ c.Z then (f x % d).toNat else σ x with hτ0
    have h0 : ∀ x ∉ c.Z, τ0 x = σ x := fun x hx => by simp [hτ0, hx]
    rw [sumOver_at (labDim E) c.Z hZn _ σ τ0 h0 fun l hl => by
      rw [hL]; simpa [hτ0, hl] using (emod_val d hd (f l)).1]
    · refine ite_eq_left_of_eq_true _ _ (eq_true ((h.second d hm _).2 fun l hl hk => ?_))
      rw [hfb τ0 h0]
      by_cases hz : l ∈ c.Z
      · simpa [hτ0, hz] using (emod_val d hd (f l)).2
      · rw [h0 l hz]
        rcases (inL_iff l).1 hl with hb | hb
        · exact hB l hb
        · exact absurd ((mem_Z l).2 ⟨hb, hk⟩) hz
    · intro τ h1 h2 hne l hl
      have hu : ∀ u ∈ c.U, (d : ℤ) ∣ lv (c.fz fun x => (τ x : ℤ)) (c.R u) := by
        by_contra hc; exact hne (ite_eq_right_of_eq_false _ _ (eq_false hc))
      obtain ⟨hlI, hk⟩ := (mem_Z l).1 hl
      have h3 := (h.second d hm _).1 hu l ((inL_iff l).2 (.inr hlI)) hk
      rw [hfb τ h1] at h3
      have h4 := emod_val d hd (f l)
      have h5 : (d : ℤ) ∣ (τ l : ℤ) - ((f l % d).toNat : ℕ) := by
        have e : ((τ l : ℤ) - f l) - (((f l % d).toNat : ℕ) - f l) =
            (τ l : ℤ) - ((f l % d).toNat : ℕ) := by ring
        rw [← e]; exact dvd_sub h3 h4.2
      have h6 := h2 l hl
      rw [hL] at h6
      simpa [hτ0, hl] using (eq_iff_dvd h6 h4.1).2 h5
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)]
    refine (sumOver_congr _ _ _ _ _ fun τ h1 h2 => ?_).trans (sumOver_zero (labDim E) c.Z σ)
    refine ite_eq_right_of_eq_false _ _ (eq_false fun hu => hB (hBC τ h1 ?_))
    exact fun l hl hk => (h.second d hm _).1 hu l hl hk

theorem U_length : c.U.length = nsum c.cU c.W c.off := by
  rw [nsum_eq]
  have : List.range' c.off c.W = c.I := by rw [I, List.range'_eq_map_range]
  rw [this, U]
  generalize c.I = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases hx : c.kd x = 1
    · simp only [hx, decide_true, ite_true, List.length_cons, ih]
      simp [cU, ifK_eq, hx, add_comm]
    · have : Nat.beq (c.kd x) 1 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact hx
      simp only [hx, decide_false, Bool.false_eq_true, ite_false, ih]
      simp [cU, ifK_eq, this]

end Cert

/-- A power of the dimension as an even power of its root. -/
theorem rt_pow_two {s : ℂ} (d k : ℕ) (h : s = (d : ℂ) ^ k) : s = rt d ^ (2 * k) := by
  rw [h, pow_mul, rt_sq']

/-- The root times a power of the dimension as an odd power of the root. -/
theorem rt_pow_odd {s : ℂ} (d k : ℕ) (h : s = rt d * (d : ℂ) ^ k) : s = rt d ^ (2 * k + 1) := by
  rw [h, pow_succ, pow_mul, rt_sq', mul_comm]

/-- The root of a square times `f`. -/
theorem rt_sq_mul {d s : ℕ} (f : ℕ) (h : d = s ^ 2 * f) : rt d = s * rt f := by
  simp only [rt, h]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  rfl

/-- The root of a square. -/
theorem rt_sq_one {d s : ℕ} (h : d = s ^ 2) : rt d = s := by
  rw [rt_sq_mul 1 (s := s) (by simpa using h)]
  simp [rt]

/-- The checks of the certificate's own network from its runs. -/
theorem Cert.ok_net (c : Cert) {p q r u : ℕ} (le : Nat.ble c.nb c.off = true)
    (hn : c.NR 0 c.m p q r) (hl : c.LR c.off c.W r u) (hb : allR c.bndB c.nb 0 = true)
    (hc : c.Com := by exact .inl rfl) : c.OK c.net :=
  ⟨rfl, rfl, rfl, by simpa using le, hn.node, hl.lab, hb, hn.cA.trans hl.cB.symm, hc⟩

/-- Two certified networks with the same boundary equations are equal up to their powers of
`√d`. -/
theorem equal_linM (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d) (hP : ∀ k, E.phase 0 k = 0)
    (hL : ∀ l, labDim E l = d) (c0 c1 : Cert) (N0 N1 : Net) (hm0 : (d : ℤ) ∣ (c0.md : ℤ))
    (hm1 : (d : ℤ) ∣ (c1.md : ℤ)) (h0 : c0.OK N0) (h1 : c1.OK N1)
    (hn : c0.nb = c1.nb) (hC : allR (fun l => eqF (c0.C l) (c1.C l)) c0.nb 0 = true)
    (p0 q0 u0 p1 q1 u1 : ℕ) (hp0 : nsum (fun i => pw (c0.nd i)) c0.m 0 = p0)
    (hq0 : nsum (fun i => qw (c0.nd i)) c0.m 0 = q0) (hu0 : nsum c0.cU c0.W c0.off = u0)
    (hp1 : nsum (fun i => pw (c1.nd i)) c1.m 0 = p1)
    (hq1 : nsum (fun i => qw (c1.nd i)) c1.m 0 = q1) (hu1 : nsum c1.cU c1.W c1.off = u1)
    (s0 s1 : ℂ) (a0 a1 : ℕ) (hs0 : s0 = rt d ^ a0) (hs1 : s1 = rt d ^ a1)
    (hs : a0 + p0 + 2 * u0 + q1 = a1 + p1 + 2 * u1 + q0) : Equal E s0 N0 s1 N1 := by
  classical
  have hb : N0.bnd = N1.bnd := by rw [h0.bnd, h1.bnd, hn]
  refine ⟨List.Perm.of_eq hb, fun σ hσ => ?_⟩
  have hBC : c0.BC d σ ↔ c1.BC d σ := by
    unfold Cert.BC
    rw [← hn]
    refine forall₂_congr fun l hl => ?_
    rw [eqF_ok _ _ (allR_ok _ _ _ hC l (Nat.zero_le _) (by omega))]
    unfold Cert.fb
    rw [hn]
  rw [h0.eval E d hd hE hP hL hm0 σ hσ, h1.eval E d hd hE hP hL hm1 σ (hb ▸ hσ), Cert.U_length,
    Cert.U_length, hp0, hq0, hu0, hp1, hq1, hu1, hs0, hs1]
  by_cases h : c0.BC d σ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hBC.1 h))]
    have hr := rt_ne d hd
    rw [← rt_sq', ← pow_mul, ← pow_mul]
    have key : rt d ^ (a0 + p0 + 2 * u0 + q1) = rt d ^ (a1 + p1 + 2 * u1 + q0) := by rw [hs]
    have e : ∀ q, (rt d)⁻¹ ^ q * rt d ^ q = 1 := fun q => by
      rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
    calc rt d ^ a0 * (rt d ^ p0 * (rt d)⁻¹ ^ q0 * rt d ^ (2 * u0))
        = rt d ^ (a0 + p0 + 2 * u0 + q1) * (rt d)⁻¹ ^ q0 * (rt d)⁻¹ ^ q1 := by
          rw [pow_add, pow_add, pow_add]
          linear_combination
            -(rt d ^ a0 * rt d ^ p0 * rt d ^ (2 * u0) * (rt d)⁻¹ ^ q0) * e q1
      _ = rt d ^ a1 * (rt d ^ p1 * (rt d)⁻¹ ^ q1 * rt d ^ (2 * u1)) := by
          rw [key, pow_add, pow_add, pow_add]
          linear_combination
            rt d ^ a1 * rt d ^ p1 * rt d ^ (2 * u1) * (rt d)⁻¹ ^ q1 * e q0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hBC.2 h'))]
    ring

/-- `equal_linM` for certificates over the integers. -/
theorem equal_lin (E : Env) (d : ℕ) (hd : 0 < d) (hE : E.dimv 0 = d) (hP : ∀ k, E.phase 0 k = 0)
    (hL : ∀ l, labDim E l = d) (c0 c1 : Cert) (N0 N1 : Net) (h0 : c0.OK N0) (h1 : c1.OK N1)
    (hn : c0.nb = c1.nb) (hC : allR (fun l => eqF (c0.C l) (c1.C l)) c0.nb 0 = true)
    (p0 q0 u0 p1 q1 u1 : ℕ) (hp0 : nsum (fun i => pw (c0.nd i)) c0.m 0 = p0)
    (hq0 : nsum (fun i => qw (c0.nd i)) c0.m 0 = q0) (hu0 : nsum c0.cU c0.W c0.off = u0)
    (hp1 : nsum (fun i => pw (c1.nd i)) c1.m 0 = p1)
    (hq1 : nsum (fun i => qw (c1.nd i)) c1.m 0 = q1) (hu1 : nsum c1.cU c1.W c1.off = u1)
    (s0 s1 : ℂ) (a0 a1 : ℕ) (hs0 : s0 = rt d ^ a0) (hs1 : s1 = rt d ^ a1)
    (hs : a0 + p0 + 2 * u0 + q1 = a1 + p1 + 2 * u1 + q0) (z0 : c0.md = 0 := by rfl)
    (z1 : c1.md = 0 := by rfl) : Equal E s0 N0 s1 N1 :=
  equal_linM E d hd hE hP hL c0 c1 N0 N1 (by simp [z0]) (by simp [z1]) h0 h1 hn hC p0 q0 u0 p1 q1 u1
    hp0 hq0 hu0 hp1 hq1 hu1 s0 s1 a0 a1 hs0 hs1 hs

/-- The equality of two networks from the one with both scalars times one power `d ^ b`. -/
theorem equal_lin_div (E : Env) (d b : ℕ) (hd : 0 < d) {N0 N1 : Net} (s0 s1 t0 t1 : ℂ)
    (h0 : t0 = s0 * (d : ℂ) ^ b) (h1 : t1 = s1 * (d : ℂ) ^ b) (h : Equal E t0 N0 t1 N1) :
    Equal E s0 N0 s1 N1 := by
  have hb : (d : ℂ) ^ b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hd.ne')
  refine ⟨h.1, fun σ hσ => mul_right_cancel₀ hb ?_⟩
  have e := h.2 σ hσ
  rw [h0, h1] at e
  linear_combination e

end SymLin
end ArchytasZX
