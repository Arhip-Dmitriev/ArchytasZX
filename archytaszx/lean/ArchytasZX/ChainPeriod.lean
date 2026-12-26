/-
Copyright (c) 2026 Arkhip A. Dmitriev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchytasZX.ChainMeet

/-!
# A chain box periodic in its copies

* `ex_shift`: a turn linear in the copy count, `p` copies on.
* `period_chFam`: the network of `period_diagrams`.
* `period_diagrams`: a chain box whose head takes back a block of `p` copies up to a scalar, equal
  to a box-free diagram at `0 .. p - 1` copies, equals it at every count, each side under its own
  scalar of the count.
-/

namespace ArchytasZX

/-- A turn `a n + b` at `n + p` is the turn at `n` times that of `a p`. -/
theorem ex_shift {a b : ℝ} {w : ℂ} (p n : ℕ) (h : ex ((p : ℝ) * a) = w) :
    ex (((n + p : ℕ) : ℝ) * a + b) = ex ((n : ℝ) * a + b) * w := by
  rw [← h, ← ex_add]
  congr 1
  push_cast
  ring

namespace Diagram

/-- The network of `period_diagrams` at `n` copies. -/
theorem period_chFam {D : Diagram} {c : DChain} {W : ℕ} {p : ℕ} (hp : 0 < p) {E : Env}
    (hD : ∀ x y, labDim E x = labDim E y)
    (hf : famOK W (chU c W) (D.chTl c W) (D.chCp c W) (D.chHdN c W)
      (List.range D.bnd.length) = true) {ra rb : ℂ} {a b : ℕ → ℂ} {G : Net}
    (ha : ∀ n, a (n + p) = a n * ra) (hb : ∀ n, b (n + p) = b n * rb)
    (st : Equal E ra (blkNet W (chU c W) (D.chCp c W) (D.chHdN c W) p) rb
      (headNet (chU c W) (D.chHdN c W)))
    (b0 : ∀ r < p, Equal E (a r) (D.chFam c W r) (b r) G) (n : ℕ) :
    Equal E (a n) (D.chFam c W n) (b n) G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n p with h | h
    · exact b0 n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + p := ⟨n - p, by omega⟩
      have hst : Equal E ra (D.chFam c W (m + p)) rb (D.chFam c W m) :=
        fam_stepRS E hD hf p ra rb st m
      exact (hst.mul_trans (ih m (by omega))).congr_scalar (by rw [ha]; ring) (by rw [hb]; ring)

/-- A chain box whose head takes back a block of `p` copies up to `ra` and `rb`, equal to the
box-free `G` at every count below `p`, equals `G` at every count, under scalars `a` and `b` of the
count that grow by `ra` and `rb` over `p`. -/
theorem period_diagrams {D G : Diagram} {c : DChain} {W : ℕ} {p : ℕ} (hp : 0 < p)
    (h : ChainFamOK D c W) {es : List (Port × Port)} (hs : D.heldOK c es = true)
    (zD : D.legsZero) (zG : G.legsZero) (pG : G.portsOK) (hm : G.bnd.length = D.bnd.length)
    {E : Env} (hE : ∀ x y, labDim E x = E.dimv y) (hφ : ∀ j, E.phase 0 j = 0) {o : ℕ}
    (ho : D.bnd.length ≤ o)
    (hf : famOK W (chU c W) (D.chTl c W) (D.chCp c W) (D.chHdN c W)
      (List.range D.bnd.length) = true) {ra rb : ℂ} {a b : ℕ → ℂ}
    (ha : ∀ n, a (n + p) = a n * ra) (hb : ∀ n, b (n + p) = b n * rb)
    (st : Equal E ra (blkNet W (chU c W) (D.chCp c W) (D.chHdN c W) p) rb
      (headNet (chU c W) (D.chHdN c W)))
    (b0 : ∀ r < p, Equal E (a r) (D.chFam c W r) (b r) (G.toNet o)) (n : ℕ) :
    DEqual E (a n) ((D.expandChain c n).dropEnds es) (b n) G := by
  have hD : ∀ x y, labDim E x = labDim E y := fun x y => by rw [hE x 0, hE y 0]
  have hn := period_chFam hp hD hf ha hb st b0 n
  obtain ⟨pA, lA, nA⟩ := dropEnds_toNet h hs E (fun x => hE x 0) hφ n o ho
  have e := (expand_chFam h E hD o ho n).mul_trans hn
  have e' := (nA.symm.mul_trans e).congr_scalar (by ring : _ = a n) (by ring : _ = b n)
  exact DEqual_of_toNet hE (legsZero_dropEnds es (legsZero_expandChain zD c n)) zG
    (by rw [lA, hm]) (by rw [lA]; exact ho) pA pG e'

end Diagram

end ArchytasZX
