/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.OpenWidth
import ArchytasZX.Patterns
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Families of bounded width whose nodes treat all labels alike but named ones

Z spiders with phases at named labels, `W`, `T` and `Ti` nodes are sums of patterns of equal legs
and named labels (`nN_val`), so one copy and the outside of a family over one dimension `d` are
tables of patterns at every `d` above the labels (`eval_tab`). `open_pattern`: two such families
that agree as tables at the first counts (`agreeP`) are equal at every `d ≥ lo` and every `n`.
-/

namespace ArchytasZX

open Finset FamDiagram Diagram

namespace PW

open BW OW

/-! ## Nodes as sums of patterns -/

/-- The dimension as a number: `s^-2`. -/
def dE : El := [([0, -2], [1])]

/-- Every leg of `l` is `x`. -/
def alls (x : Tm) (l : List Tm) : List Eqn := l.map fun y => (y, x)

/-- The named labels of the phase vector `i` on the legs `l`. -/
def nam (C : Cal) (i : ℕ) (l : List Tm) : Nt := (List.range (C.tab.getD i []).length).flatMap fun a =>
  if C.at_ i a = (0, []) then [] else [(add (phv C i a) (cst (-1)), alls (.c a) l)]

/-- The Z spider with the phase vector `i`. -/
def zN (C : Cal) (i : ℕ) : List Tm → Nt
  | [] => (dE, []) :: nam C i []
  | h :: t => (cst 1, alls h t) :: nam C i (h :: t)

/-- One output is the input `i`, the others are 0. -/
def wR (i : Tm) : List Tm → Nt
  | [] => []
  | o :: os => (cst 1, (o, i) :: alls (.c 0) os) :: (wR i os).map fun r => (r.1, (o, .c 0) :: r.2)

/-- A node of kind `k` with the phase vector `p`. -/
def nN (C : Cal) (k : Kind) (p : ℕ) (os is : List Tm) : Nt :=
  match k, os, is with
  | .Z, os, is => zN C p (os ++ is)
  | .W, os, [i] => (cst (1 - (os.length : ℤ)), (i, .c 0) :: alls (.c 0) os) :: wR i os
  | .T, [o], [i] => [(cst 1, [(o, i)]), (cst 1, [(o, .c 0)]), (cst (-1), [(o, .c 0), (i, .c 0)])]
  | .Ti, [o], [i] => [(cst 1, [(o, i)]), (cst (-1), [(o, .c 0)]), (cst 1, [(o, .c 0), (i, .c 0)])]
  | _, _, _ => []

/-- The nodes that `nN` reads. -/
def okK (k : Kind) (os is : ℕ) : Bool :=
  match k, os, is with
  | .Z, _, _ => true
  | .W, _, 1 => true
  | .T, 1, 1 => true
  | .Ti, 1, 1 => true
  | _, _, _ => false

section nodes

variable {d : ℕ} [NeZero d] {C : Cal} {gs : List ℝ}

theorem ev_dE : ev (om C.M) (vals d gs) dE = d := by
  have h : (OW.sq d ^ 2)⁻¹ = (d : ℂ) := by
    rw [pow_two]
    exact (eq_inv_of_mul_eq_one_right (sq_sq (d := d))).symm
  simp [dE, ev, cvz, vals, xs, mono, h]

omit [NeZero d] in
theorem rd_c (ρ : List ℕ) (a : ℕ) : (Tm.c a).rd ρ = a := rfl

theorem nv_cons (z : ℂ) (vs : List ℂ) (r : El × List Eqn) (T : Nt) (ρ : List ℕ) :
    PW.nv z vs (r :: T) ρ = ev z vs r.1 * (if Sat r.2 ρ then 1 else 0) + PW.nv z vs T ρ := by
  simp [PW.nv]

theorem nv_nil (z : ℂ) (vs : List ℂ) (ρ : List ℕ) : PW.nv z vs [] ρ = 0 := by simp [PW.nv]

theorem sat_alls {x : Tm} {l : List Tm} {ρ : List ℕ} :
    Sat (alls x l) ρ ↔ ∀ v ∈ l.map (Tm.rd ρ), v = x.rd ρ := by
  simp [Sat, alls]

theorem sat_cons {e : Eqn} {l : List Eqn} {ρ : List ℕ} :
    Sat (e :: l) ρ ↔ e.1.rd ρ = e.2.rd ρ ∧ Sat l ρ := by simp [Sat]

theorem nam_val (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (i : ℕ) (l : List Tm) (ρ : List ℕ) :
    PW.nv (om C.M) (vals d gs) (nam C i l) ρ = ∑ a ∈ range (C.tab.getD i []).length,
      if ∀ v ∈ l.map (Tm.rd ρ), v = a then ex ((env C d gs).phase i a) - 1 else 0 := by
  rw [fsum_list, nam]
  induction List.range (C.tab.getD i []).length with
  | nil => simp [PW.nv]
  | cons a r ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : C.at_ i a = (0, [])
    · have h1 : ex ((env C d gs).phase i a) = 1 := by
        rw [← ev_phv (d := d) hM hphi, phv, h, ev_pt' hM hphi, pow_zero, mono_nil, one_mul]
      simp [h, h1]
    · rw [ite_eq_right h, List.singleton_append, nv_cons]
      congr 1
      rw [ev_add, ev_phv hM hphi, ev_cst]
      simp only [sat_alls, rd_c]
      push_cast
      split_ifs <;> ring

theorem phase_out (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {i a : ℕ}
    (h : (C.tab.getD i []).length ≤ a) : ex ((env C d gs).phase i a) = 1 := by
  have : C.at_ i a = (0, []) := by
    rw [Cal.at_, List.getD_eq_default _ _ h]
  rw [← ev_phv (d := d) hM hphi, phv, this, ev_pt' hM hphi, pow_zero, mono_nil, one_mul]

theorem zN_val (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {i : ℕ}
    (hi : (C.tab.getD i []).length ≤ d) (l : List Tm) (ρ : List ℕ) (hl : ∀ x ∈ l, x.rd ρ < d) :
    tZ d ((env C d gs).phase i) (l.map (Tm.rd ρ)) =
      PW.nv (om C.M) (vals d gs) (zN C i l) ρ := by
  have split : tZ d ((env C d gs).phase i) (l.map (Tm.rd ρ)) =
      (∑ k ∈ range d, if ∀ v ∈ l.map (Tm.rd ρ), v = k then (1 : ℂ) else 0) +
        PW.nv (om C.M) (vals d gs) (nam C i l) ρ := by
    rw [nam_val hM hphi, tZ]
    have : ∑ a ∈ range (C.tab.getD i []).length,
        (if ∀ v ∈ l.map (Tm.rd ρ), v = a then ex ((env C d gs).phase i a) - 1 else 0) =
        ∑ a ∈ range d,
          if ∀ v ∈ l.map (Tm.rd ρ), v = a then ex ((env C d gs).phase i a) - 1 else 0 := by
      refine Finset.sum_subset (Finset.range_mono hi) fun a _ ha => ?_
      rw [phase_out hM hphi (Nat.le_of_not_lt fun h => ha (Finset.mem_range.2 h)), sub_self,
        ite_self]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [split]
  cases l with
  | nil =>
    rw [zN, nv_cons, ev_dE]
    simp [Sat]
  | cons h t =>
    rw [zN, nv_cons, ev_cst]
    congr 1
    rw [Finset.sum_eq_single (h.rd ρ)]
    · simp only [sat_alls, List.map_cons, List.forall_mem_cons, true_and]
      split_ifs <;> simp
    · intro b _ hb
      rw [ite_eq_right]
      intro H
      exact hb (H _ (by simp)).symm
    · intro H
      exact absurd (Finset.mem_range.2 (hl h List.mem_cons_self)) H

theorem wR_val (i : Tm) (ρ : List ℕ) : ∀ os : List Tm,
    PW.nv (om C.M) (vals d gs) (wR i os) ρ =
      if i.rd ρ = 0 then (if ∀ o ∈ os.map (Tm.rd ρ), o = 0 then (os.length : ℂ) else 0)
      else if (os.map (Tm.rd ρ)).filter (· ≠ 0) = [i.rd ρ] then 1 else 0
  | [] => by
    rw [wR, nv_nil]
    split_ifs <;> simp_all
  | o :: os => by
    have step : PW.nv (om C.M) (vals d gs) ((wR i os).map fun r => (r.1, (o, .c 0) :: r.2)) ρ =
        (if o.rd ρ = 0 then 1 else 0) * PW.nv (om C.M) (vals d gs) (wR i os) ρ := by
      induction wR i os with
      | nil => simp [PW.nv]
      | cons r T ih =>
        rw [List.map_cons, nv_cons, ih, nv_cons]
        simp only [sat_cons, rd_c]
        by_cases h : o.rd ρ = 0 <;> simp [h]
    rw [wR, nv_cons, step, wR_val i ρ os, ev_cst]
    simp only [sat_cons, sat_alls, rd_c, List.map_cons, List.forall_mem_cons, List.length_cons]
    have none : (os.map (Tm.rd ρ)).filter (· ≠ 0) = [] ↔ ∀ o ∈ os.map (Tm.rd ρ), o = 0 := by
      simp [List.filter_eq_nil_iff]
    by_cases hi : i.rd ρ = 0
    · simp only [hi, ite_true]
      by_cases h1 : o.rd ρ = 0 <;> by_cases h2 : ∀ o ∈ os.map (Tm.rd ρ), o = 0
      · simp only [h1, true_and, ite_true]
        rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
        push_cast; ring
      · simp only [h1, h2, true_and, ite_true, ite_false]; ring
      · simp [h1]
      · simp [h1]
    · simp only [hi, ite_false]
      by_cases h1 : o.rd ρ = 0
      · have : ¬ o.rd ρ = i.rd ρ := fun h => hi (h ▸ h1)
        simp only [h1, ite_true, one_mul]
        rw [ite_eq_right (fun h => hi h.1.symm)]
        simp
      · rw [ite_eq_right h1, zero_mul, add_zero, List.filter_cons_of_pos (by simpa using h1)]
        by_cases h2 : ∀ o ∈ os.map (Tm.rd ρ), o = 0
        · have h3 : (∀ o ∈ os.map (Tm.rd ρ), o = 0) ↔ True := iff_true_intro h2
          rw [none.2 h2]
          simp only [h3, and_true]
          simp
        · have : ¬ (os.map (Tm.rd ρ)).filter (· ≠ 0) = [] := fun h => h2 (none.1 h)
          rw [ite_eq_right fun h => h2 h.2, ite_eq_right]
          · simp
          · intro h
            injection h with _ h
            exact this h

theorem nN_val (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) {k : Kind} {p : ℕ}
    (hp : (C.tab.getD p []).length ≤ d) {os is : List Tm} (hk : okK k os.length is.length = true)
    (ρ : List ℕ) (ho : ∀ x ∈ os, x.rd ρ < d) (hi : ∀ x ∈ is, x.rd ρ < d) :
    val (env C d gs) id ⟨k, os.map (Tm.rd ρ), is.map (Tm.rd ρ), 0, p⟩ =
      PW.nv (om C.M) (vals d gs) (nN C k p os is) ρ := by
  have hd : (env C d gs).dimv 0 = d := rfl
  cases k with
  | Z =>
    simp only [val, List.map_id, hd, nN, ← List.map_append]
    exact zN_val hM hphi hp _ ρ fun x hx => (List.mem_append.1 hx).elim (ho x) (hi x)
  | W =>
    match is, hk with
    | [i], _ =>
      have li := hi i List.mem_cons_self
      simp only [val, List.map_id, hd, nN, List.map_cons, List.map_nil, id, tW, li, true_and]
      rw [nv_cons, wR_val, ev_cst]
      simp only [sat_cons, sat_alls, rd_c]
      by_cases h : i.rd ρ = 0
      · simp only [h, true_and, ite_true]
        split_ifs <;> push_cast <;> ring
      · simp [h]
  | T =>
    match os, is, hk with
    | [o], [i], _ =>
      simp only [val, List.map_id, nN, List.map_cons, List.map_nil, id, tT, nv_cons, nv_nil, ev_cst,
        sat_cons, rd_c]
      by_cases h1 : o.rd ρ = 0 <;> by_cases h2 : i.rd ρ = 0 <;> by_cases h3 : o.rd ρ = i.rd ρ <;>
        simp_all [Sat]
  | Ti =>
    match os, is, hk with
    | [o], [i], _ =>
      simp only [val, List.map_id, nN, List.map_cons, List.map_nil, id, tTi, nv_cons, nv_nil,
        ev_cst, sat_cons, rd_c]
      have : 1 ≤ i.rd ρ ↔ i.rd ρ ≠ 0 := Nat.one_le_iff_ne_zero
      by_cases h1 : o.rd ρ = 0 <;> by_cases h2 : i.rd ρ = 0 <;> by_cases h3 : o.rd ρ = i.rd ρ <;>
        simp_all [Sat]
  | _ => simp [okK] at hk

end nodes

/-! ## Tables of a template -/

/-- A table over `K'` legs as equations between the legs `f 0, …, f (K' - 1)`. -/
def toNt (f : ℕ → ℕ) (T : Tab) : Nt := T.map fun r => (r.1, r.2.zipIdx.map fun x =>
  (.v (f x.2), match x.1 with
    | .v j => .v (f j)
    | .c a => .c a))

/-- The product of tables of equations over `K` legs. -/
def prodT (phi : List ℤ) (K : ℕ) (l : List Nt) : Tab := l.foldl (mulN phi) [(cst 1, top K)]

/-- The leg that a source is, among the cuts `a` and `z`, the slots and the inner wires. -/
def ix (w nb : ℕ) : Src → Tm
  | .a i => .v i
  | .z i => .v (w + i)
  | .s i => .v (2 * w + i)
  | .u i => .v (2 * w + nb + i)

/-- A source within its list. -/
def okS (w nb m : ℕ) : Src → Bool
  | .a i => decide (i < w)
  | .z i => decide (i < w)
  | .s i => decide (i < nb)
  | .u i => decide (i < m)

/-- The legs of a node. -/
def legs (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w nb : ℕ) (x : ℕ)
    (o : Bool) (n : ℕ) : List Tm := (List.range n).map fun i => ix w nb (src F W A Z ⟨x, o, i⟩)

/-- The nodes `l` as tables of equations. -/
def part (C : Cal) (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w nb : ℕ)
    (l : List DNode) : List Nt := l.map fun x => nN C x.kind x.ph
  (legs F W A Z w nb x.id true x.outs.length) (legs F W A Z w nb x.id false x.ins.length)

/-- The nodes `l` are read, their legs and labels in range. -/
def okPt (lo : ℕ) (C : Cal) (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port)
    (w nb : ℕ) (l : List DNode) : Bool :=
  (l.all fun x => decide (x.dim = 0) && okK x.kind x.outs.length x.ins.length &&
    decide ((C.tab.getD x.ph []).length ≤ lo) &&
    ((List.range x.outs.length).all fun i => okS w nb W.length (src F W A Z ⟨x.id, true, i⟩)) &&
    ((List.range x.ins.length).all fun i => okS w nb W.length (src F W A Z ⟨x.id, false, i⟩))) &&
  (part C F W A Z w nb l).all (okN lo (2 * w + nb + W.length))

/-- The table of the nodes `l` over the cuts and the slots. -/
def partT (C : Cal) (F : FamDiagram) (W : List (Port × Port)) (A Z : List Port) (w nb : ℕ)
    (l : List DNode) : Tab :=
  dropN C.phi dE W.length (prodT C.phi (2 * w + nb + W.length) (part C F W A Z w nb l))

section tables

variable {d : ℕ} [NeZero d] {C : Cal} {gs : List ℝ} {lo : ℕ}

theorem getD_app (l r : List ℕ) (i : ℕ) : (l ++ r).getD i 0 =
    if i < l.length then l.getD i 0 else r.getD (i - l.length) 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]

theorem ix_rd {w nb m : ℕ} {u a z s v : List ℕ} (ha : a.length = w) (hz : z.length = w)
    (hv : v.length = nb) (e : ∀ i < nb, s.getD i 0 = v.getD i 0) {x : Src}
    (h : okS w nb m x = true) : (ix w nb x).rd (a ++ z ++ v ++ u) = x.rd u a z s := by
  cases x with
  | a i =>
    have : i < w := of_decide_eq_true h
    simp only [ix, Tm.rd, Src.rd, getD_app, List.length_append, ha, hz, hv]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left this]
  | z i =>
    have : i < w := of_decide_eq_true h
    simp only [ix, Tm.rd, Src.rd, getD_app, List.length_append, ha, hz, hv]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  | s i =>
    have : i < nb := of_decide_eq_true h
    simp only [ix, Tm.rd, Src.rd, getD_app, List.length_append, ha, hz, hv]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), e i this]
    congr 1; omega
  | u i =>
    simp only [ix, Tm.rd, Src.rd, getD_app, List.length_append, ha, hz, hv]
    rw [ite_eq_right (by omega)]
    congr 1; omega

variable {z : ℂ} {vs : List ℂ} {phi : List ℤ}

theorem prodT_spec (hz : cvz z phi = 0) (hx : ∀ x ∈ vs, x ≠ 0) {K : ℕ} {l : List Nt}
    (hl : l.all (okN lo K) = true) : TInv lo K (prodT phi K l) ∧ ∀ ρ,
      tv z vs (prodT phi K l) ρ = (l.map fun N => PW.nv z vs N ρ).prod := by
  have key : ∀ (l : List Nt) (T : Tab), TInv lo K T → l.all (okN lo K) = true →
      TInv lo K (l.foldl (mulN phi) T) ∧ ∀ ρ, tv z vs (l.foldl (mulN phi) T) ρ =
        tv z vs T ρ * (l.map fun N => PW.nv z vs N ρ).prod := by
    intro l
    induction l with
    | nil => intro T hT _; exact ⟨hT, fun ρ => by simp⟩
    | cons N l ih =>
      intro T hT h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨i1, i2⟩ := mulN_spec hz hx hT h.1
      obtain ⟨j1, j2⟩ := ih _ i1 h.2
      refine ⟨j1, fun ρ => ?_⟩
      rw [List.foldl_cons, j2, i2, List.map_cons, List.prod_cons, mul_assoc]
  have h0 : TInv lo K [((cst 1 : El), top K)] := fun r hr => by
    rw [List.mem_singleton] at hr; rw [hr]; exact top_inv
  obtain ⟨k1, k2⟩ := key l _ h0 hl
  refine ⟨k1, fun ρ => ?_⟩
  rw [prodT, k2]
  simp [tv, ev_cst, top_holds]

theorem toNt_ok {K K' : ℕ} {f : ℕ → ℕ} {T : Tab} (hT : TInv lo K' T) (hf : ∀ i < K', f i < K) :
    okN lo K (toNt f T) = true := by
  simp only [okN, toNt, okE, List.all_map, List.all_eq_true, Function.comp_apply, Bool.and_eq_true]
  intro r hr x hx
  have hi := hT r hr
  obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
  rw [hi.1] at h1
  have e : r.2.at x.2 = x.1 := by
    rw [Pat.at, List.getD_eq_getElem _ _ (by rw [hi.1]; exact h1), ← h2]
  refine ⟨decide_eq_true (hf _ h1), ?_⟩
  cases e' : x.1 with
  | v j =>
    rw [e'] at e
    exact decide_eq_true (hf _ ((hi.leg h1 e).1.trans_lt h1))
  | c a =>
    rw [e'] at e
    exact decide_eq_true (hi.lab h1 e)

theorem toNt_val {K' : ℕ} {f : ℕ → ℕ} {T : Tab} (hT : TInv lo K' T) {ρ ρ' : List ℕ}
    (h : ∀ i < K', ρ.getD (f i) 0 = ρ'.getD i 0) :
    PW.nv z vs (toNt f T) ρ = tv z vs T ρ' := by
  rw [PW.nv, tv, toNt, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hi := hT r hr
  simp only [Function.comp_apply]
  congr 1
  refine if_congr ?_ rfl rfl
  have rdj : ∀ i < K', (match r.2.at i with
      | .v j => Tm.v (f j)
      | .c a => Tm.c a).rd ρ = (r.2.at i).rd ρ' := by
    intro i hi'
    cases e : r.2.at i with
    | c a => rfl
    | v j => exact h j ((hi.leg hi' e).1.trans_lt hi')
  constructor
  · intro H i hi'
    have hm : (r.2[i], i) ∈ r.2.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hi'])
    have := H _ (List.mem_map.2 ⟨_, hm, rfl⟩)
    have e : r.2.at i = r.2[i] := List.getD_eq_getElem _ _ hi'
    rw [hi.1] at hi'
    have q := rdj i hi'
    rw [e] at q
    rw [← h i hi', ← Pat.at, e, ← q]
    exact this
  · intro H e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
    have e : r.2.at x.2 = x.1 := by
      rw [Pat.at, List.getD_eq_getElem _ _ h1, ← h2]
    have := H x.2 h1
    rw [hi.1] at h1
    have q := rdj x.2 h1
    rw [e] at q
    rw [← Pat.at, e] at this
    change ρ.getD (f x.2) 0 = _
    rw [h x.2 h1, this]
    exact q.symm

theorem part_tab (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (hlo : lo ≤ d) {F : FamDiagram}
    (hph : F.ph = []) {W : List (Port × Port)} {A Z : List Port} {w nb : ℕ} {l : List DNode}
    (h : okPt lo C F W A Z w nb l = true) (n j : ℕ) {a c s v : List ℕ} (ha : a.length = w)
    (hc : c.length = w) (hv : v.length = nb) (e : ∀ i < nb, s.getD i 0 = v.getD i 0)
    (hr : ∀ i < 2 * w + nb, (a ++ c ++ v).getD i 0 < d) :
    ((vecs (List.replicate W.length d)).map fun u =>
      ((l.map (nodeOf F n j (loc F W A Z u a c s))).map (val (env C d gs) id)).prod).sum =
      tv (om C.M) (vals d gs) (partT C F W A Z w nb l) (a ++ c ++ v) := by
  rw [okPt, Bool.and_eq_true] at h
  have hx : ∀ x ∈ vals d gs, x ≠ 0 := xs_ne ex_ne'
  obtain ⟨p1, p2⟩ := prodT_spec (z := om C.M) (vs := vals d gs) hphi hx h.2
  obtain ⟨-, q2⟩ := dropN_spec hphi hx hlo ev_dE W.length p1
  rw [partT, ← q2 _ (by simp [ha, hc, hv]; omega) hr]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨u1, u2⟩ := vecs_rep hu
  rw [p2, part, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x hxl => ?_)
  have hn := List.all_eq_true.1 h.1 x hxl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨hdim, hk⟩, hp⟩, ho⟩, hi⟩ := hn
  have rd : ∀ (o : Bool) (m : ℕ), ((List.range m).all fun i =>
      okS w nb W.length (src F W A Z ⟨x.id, o, i⟩)) = true →
      ((List.range m).map fun i => loc F W A Z u a c s ⟨x.id, o, i⟩) =
        (legs F W A Z w nb x.id o m).map (Tm.rd (a ++ c ++ v ++ u)) := by
    intro o m hm
    rw [legs, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [Function.comp_apply, ix_rd ha hc hv e (List.all_eq_true.1 hm i hi), loc_src]
  have low : ∀ (o : Bool) (m : ℕ), ((List.range m).all fun i =>
      okS w nb W.length (src F W A Z ⟨x.id, o, i⟩)) = true →
      ∀ y ∈ legs F W A Z w nb x.id o m, y.rd (a ++ c ++ v ++ u) < d := by
    intro o m hm y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have ok := List.all_eq_true.1 hm i hi
    have all : ∀ i < 2 * w + nb + W.length, (a ++ c ++ v ++ u).getD i 0 < d := by
      intro i hi
      rw [getD_app]
      have hl : (a ++ c ++ v).length = 2 * w + nb := by simp [ha, hc, hv]; omega
      split_ifs with h'
      · exact hr i (by omega)
      · exact u2 _ (by omega)
    cases hs : src F W A Z ⟨x.id, o, i⟩ with
    | a k => rw [hs] at ok; have : k < w := of_decide_eq_true ok; exact all _ (by omega)
    | z k => rw [hs] at ok; have : k < w := of_decide_eq_true ok; exact all _ (by omega)
    | s k => rw [hs] at ok; have : k < nb := of_decide_eq_true ok; exact all _ (by omega)
    | u k => rw [hs] at ok; have : k < W.length := of_decide_eq_true ok; exact all _ (by omega)
  simp only [Function.comp_apply, nodeOf, hph, hdim, rd _ _ ho, rd _ _ hi]
  exact nN_val hM hphi (hp.trans hlo) (by simpa [legs] using hk) _ (low _ _ ho) (low _ _ hi)

end tables

/-! ## Copies as a linear map -/

/-- No copy: the first cut is the last. -/
def diag (w : ℕ) : Pat := (List.range w ++ List.range w).map .v

/-- One copy `T` more after the copies `M`, both over two cuts of `w` wires. -/
def grow (phi : List ℤ) (w : ℕ) (T M : Tab) : Tab :=
  dropN phi dE w (mulN phi (mulN phi [(cst 1, top (2 * w + w))]
    (toNt (fun i => if i < w then i else i + w) M))
    (toNt (fun i => if i < w then 2 * w + i else i) T))

/-- The outside `O`, over the cuts and `nb` slots, with the copies `M`, over the slots. -/
def close (phi : List ℤ) (w nb : ℕ) (O M : Tab) : Tab :=
  dropN phi dE (w + w) (mulN phi (mulN phi [(cst 1, top (nb + (w + w)))]
    (toNt (fun i => if i < 2 * w then nb + i else i - 2 * w) O)) (toNt (fun i => nb + i) M))

section linear

variable {d : ℕ} [NeZero d] {gs : List ℝ} {C : Cal} {lo : ℕ}

/-- The values of a cut or of the slots. -/
abbrev Cs (w d : ℕ) : List (List ℕ) := vecs (List.replicate w d)

/-- The values of the tables of two cuts. -/
abbrev V := List ℕ → List ℕ → ℂ

/-- `g` on the values of two cuts. -/
noncomputable def cutf (w d : ℕ) (g : V) : V := fun a c =>
  if a ∈ Cs w d ∧ c ∈ Cs w d then g a c else 0

/-- One copy with the entries `T` more. -/
noncomputable def fm (w d : ℕ) (T : V) : V →ₗ[ℂ] V where
  toFun M := cutf w d fun a c => ((Cs w d).map fun b => M a b * T b c).sum
  map_add' M N := by
    funext a c
    simp only [cutf, Pi.add_apply]
    split_ifs
    · rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun b _ => by ring)
    · simp
  map_smul' r M := by
    funext a c
    simp only [cutf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun b _ => by ring)
    · simp

/-- The outside with the entries `O` around the copies. -/
noncomputable def fo (w nb d : ℕ) (O : V) : V →ₗ[ℂ] (List ℕ → ℂ) where
  toFun M := fun x => if x ∈ Cs nb d then ((Cs w d).map fun a => ((Cs w d).map fun c =>
    O (a ++ c) x * M a c).sum).sum else 0
  map_add' M N := by
    funext x
    simp only [Pi.add_apply]
    split_ifs
    · rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun b _ => by ring)
    · simp
  map_smul' r M := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun b _ => by ring)
    · simp

omit [NeZero d] in
theorem fm_apply (w : ℕ) (T M : V) (a c : List ℕ) : fm w d T M a c =
    cutf w d (fun a c => ((Cs w d).map fun b => M a b * T b c).sum) a c := rfl

omit [NeZero d] in
theorem fo_apply (w nb : ℕ) (O M : V) (x : List ℕ) : fo w nb d O M x =
    if x ∈ Cs nb d then ((Cs w d).map fun a => ((Cs w d).map fun c =>
      O (a ++ c) x * M a c).sum).sum else 0 := rfl

/-- The value of a table over two cuts. -/
noncomputable def vt (w d : ℕ) (z : ℂ) (vs : List ℂ) (M : Tab) : V :=
  cutf w d fun a c => tv z vs M (a ++ c)

omit [NeZero d] in
theorem app_low {j k : ℕ} {a c : List ℕ} (ha : a ∈ Cs j d) (hc : c ∈ Cs k d) :
    (a ++ c).length = j + k ∧ ∀ i < j + k, (a ++ c).getD i 0 < d := by
  obtain ⟨a1, a2⟩ := vecs_rep ha
  obtain ⟨c1, c2⟩ := vecs_rep hc
  refine ⟨by simp [a1, c1], fun i hi => ?_⟩
  rw [getD_app]
  split_ifs with h
  · exact a2 i (by omega)
  · exact c2 _ (by omega)

omit [NeZero d] in
theorem vecs_add (f : List ℕ → ℂ) (k : ℕ) : ∀ j : ℕ, ((Cs (j + k) d).map f).sum =
    ((Cs j d).map fun a => ((Cs k d).map fun c => f (a ++ c)).sum).sum := by
  intro j
  induction j generalizing f with
  | zero => simp [Cs, vecs]
  | succ j ih =>
    have e : ∀ m, Cs (m + 1) d = (List.range d).flatMap fun v => (Cs m d).map (v :: ·) := fun _ => rfl
    rw [show j + 1 + k = (j + k) + 1 by omega, e (j + k), sum_flatMap']
    conv_rhs => rw [e j, sum_flatMap']
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    rw [List.map_map, List.map_map, ih]
    rfl

variable {z : ℂ} {vs : List ℂ} {phi : List ℤ}

omit [NeZero d] in
theorem top_tab (K : ℕ) : TInv lo K [((cst 1 : El), top K)] ∧
    ∀ ρ, tv z vs [((cst 1 : El), top K)] ρ = 1 :=
  ⟨fun r hr => by rw [List.mem_singleton] at hr; rw [hr]; exact top_inv,
    fun ρ => by simp [tv, ev_cst, top_holds]⟩

section spec

variable (hz : cvz z phi = 0) (hx : ∀ x ∈ vs, x ≠ 0) (hd : lo ≤ d) (he : ev z vs dE = d)

include hz hx hd he

omit [NeZero d] in
theorem grow_spec {w : ℕ} {T M : Tab} (hT : TInv lo (w + w) T) (hM : TInv lo (w + w) M) :
    TInv lo (w + w) (grow phi w T M) ∧
      vt w d z vs (grow phi w T M) = fm w d (vt w d z vs T) (vt w d z vs M) := by
  obtain ⟨t1, t2⟩ := top_tab (lo := lo) (z := z) (vs := vs) (2 * w + w)
  obtain ⟨m1, m2⟩ := mulN_spec hz hx t1 (toNt_ok (K := 2 * w + w)
    (f := fun i => if i < w then i else i + w) hM fun i hi => by split_ifs <;> omega)
  obtain ⟨n1, n2⟩ := mulN_spec hz hx m1 (toNt_ok (K := 2 * w + w)
    (f := fun i => if i < w then 2 * w + i else i) hT fun i hi => by split_ifs <;> omega)
  obtain ⟨d1, d2⟩ := dropN_spec hz hx hd he w n1
  refine ⟨fun r hr => by rw [← two_mul]; exact d1 r hr, ?_⟩
  funext a c
  rw [fm_apply, vt, cutf, cutf]
  split_ifs with h
  swap; · rfl
  obtain ⟨ha, hc⟩ := h
  obtain ⟨l1, l2⟩ := app_low ha hc
  rw [grow, ← d2 (a ++ c) (by rw [l1]; omega) fun i hi => l2 i (by omega)]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  have a1 := (vecs_rep ha).1
  have b1 := (vecs_rep hb).1
  have c1 := (vecs_rep hc).1
  rw [n2, m2, t2, one_mul, vt, vt, cutf, cutf, ite_eq_left ⟨ha, hb⟩, ite_eq_left ⟨hb, hc⟩,
    toNt_val hM (ρ' := a ++ b), toNt_val hT (ρ' := b ++ c)]
  · intro i hi
    simp only [getD_app, List.length_append, a1, b1, c1]
    split_ifs <;> first | omega | (congr 1; omega)
  · intro i hi
    simp only [getD_app, List.length_append, a1, b1, c1]
    split_ifs <;> first | omega | (congr 1; omega)

omit [NeZero d] in
theorem close_spec {w nb : ℕ} {O M : Tab} (hO : TInv lo (2 * w + nb) O)
    (hM : TInv lo (w + w) M) {x : List ℕ} (hs : x ∈ Cs nb d) :
    tv z vs (close phi w nb O M) x =
      fo w nb d (fun a x => tv z vs O (a ++ x)) (vt w d z vs M) x := by
  obtain ⟨t1, t2⟩ := top_tab (lo := lo) (z := z) (vs := vs) (nb + (w + w))
  obtain ⟨m1, m2⟩ := mulN_spec hz hx t1 (toNt_ok (K := nb + (w + w))
    (f := fun i => if i < 2 * w then nb + i else i - 2 * w) hO fun i hi => by split_ifs <;> omega)
  obtain ⟨n1, n2⟩ := mulN_spec hz hx m1 (toNt_ok (K := nb + (w + w))
    (f := fun i => nb + i) hM fun i hi => by omega)
  obtain ⟨-, d2⟩ := dropN_spec hz hx hd he (w + w) n1
  obtain ⟨x1, x2⟩ := vecs_rep hs
  rw [close, ← d2 x x1 x2, vecs_add _ w w]
  rw [fo_apply, ite_eq_left hs]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have a1 := (vecs_rep ha).1
  have c1 := (vecs_rep hc).1
  rw [n2, m2, t2, one_mul, vt, cutf, ite_eq_left ⟨ha, hc⟩,
    toNt_val hO (ρ' := a ++ c ++ x), toNt_val hM (ρ' := a ++ c)]
  · intro i hi
    simp only [getD_app, List.length_append, a1, x1, c1]
    split_ifs <;> first | omega | (congr 1; omega)
  · intro i hi
    simp only [getD_app, List.length_append, a1, x1, c1]
    split_ifs <;> first | omega | (congr 1; omega)

end spec

omit [NeZero d] in
theorem diag_holds {w : ℕ} {a c : List ℕ} (ha : a ∈ Cs w d) (hc : c ∈ Cs w d) :
    Holds (diag w) (a ++ c) ↔ a = c := by
  have a1 := (vecs_rep ha).1
  have c1 := (vecs_rep hc).1
  have at1 : ∀ i < w, (diag w).at i = .v i := fun i hi => by
    simp [diag, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
  have at2 : ∀ i < w, (diag w).at (w + i) = .v i := fun i hi => by
    simp [diag, List.getD_eq_getElem?_getD, List.getElem?_append_right, hi]
  have hl : (diag w).length = w + w := by simp [diag]
  constructor
  · intro H
    refine List.ext_getElem (by rw [a1, c1]) fun i h1 h2 => ?_
    have := H (w + i) (by omega)
    rw [← Pat.at, at2 i (by omega), Tm.rd, getD_app, getD_app, ite_eq_right (by omega),
      ite_eq_left h1, a1, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h1,
      List.getD_eq_getElem _ _ h2] at this
    exact this.symm
  · rintro rfl i hi
    rw [hl] at hi
    rw [← Pat.at]
    by_cases h : i < w
    · rw [at1 i h]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = w + j := ⟨i - w, by omega⟩
      rw [at2 j (by omega), Tm.rd, getD_app, getD_app, ite_eq_right (by omega),
        ite_eq_left (by omega), a1, Nat.add_sub_cancel_left]

omit [NeZero d] in
/-- The copies as powers of the linear map. -/
theorem pow_prodL {w : ℕ} {T : V} {S : ℕ → V}
    (hS : ∀ j, ∀ a ∈ Cs w d, ∀ c ∈ Cs w d, S j a c = T a c) (n : ℕ) {a c : List ℕ}
    (ha : a ∈ Cs w d) (hc : c ∈ Cs w d) :
    ((fm w d T ^ n) (vt w d z vs [(cst 1, diag w)])) a c = prodL (Cs w d) S n a c := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero, Module.End.one_apply, vt, cutf, ite_eq_left ⟨ha, hc⟩, prodL]
    simp [tv, ev_cst, diag_holds ha hc]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, fm_apply, cutf, ite_eq_left ⟨ha, hc⟩, prodL]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    rw [ih hb, hS n b hb c hc]

end linear

/-! ## The check -/

/-- A side as tables: one copy, the outside, the wires of the cut, the copies and the scalar. -/
structure Tb where
  T : Tab
  O : Tab
  w : ℕ
  c : Cn

section force

variable {α γ β : Type}

/-- `k n`, the kernel evaluating `n` first. -/
def fNat (n : ℕ) (k : ℕ → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- `k i`, the kernel evaluating `i` first. -/
def fInt (i : ℤ) (k : ℤ → β) : β :=
  match i with
  | .ofNat n => fNat n fun n => k (.ofNat n)
  | .negSucc n => fNat n fun n => k (.negSucc n)

/-- `k l`, the kernel evaluating the elements of `l` first by `f`. -/
def fList (f : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | x :: l, k => f x fun x => fList f l fun l => k (x :: l)

/-- `k p`, the kernel evaluating the parts of `p` first by `f` and `g`. -/
def fPair (f : α → (α → β) → β) (g : γ → (γ → β) → β) (p : α × γ) (k : α × γ → β) : β :=
  match p with
  | (a, b) => f a fun a => g b fun b => k (a, b)

/-- `k x`, the kernel evaluating `x` first. -/
def fTm (x : Tm) (k : Tm → β) : β :=
  match x with
  | .v i => fNat i fun i => k (.v i)
  | .c a => fNat a fun a => k (.c a)

/-- `k a`, the kernel evaluating `a` first. -/
def fEl : El → (El → β) → β := fList (fPair (fList fInt) (fList fInt))

/-- `k T`, the kernel evaluating `T` first. -/
def fTab : Tab → (Tab → β) → β := fList (fPair fEl (fList fTm))

theorem fNat_eq (n : ℕ) (k : ℕ → β) : fNat n k = k n := by cases n <;> rfl

theorem fInt_eq (i : ℤ) (k : ℤ → β) : fInt i k = k i := by
  cases i <;> simp only [fInt, fNat_eq]

theorem fList_eq {f : α → (α → β) → β} (hf : ∀ x k, f x k = k x) :
    ∀ (l : List α) (k : List α → β), fList f l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [fList, hf, fList_eq hf l]

theorem fPair_eq {f : α → (α → β) → β} {g : γ → (γ → β) → β} (hf : ∀ x k, f x k = k x)
    (hg : ∀ x k, g x k = k x) (p : α × γ) (k : α × γ → β) : fPair f g p k = k p := by
  obtain ⟨a, b⟩ := p
  rw [fPair, hf, hg]

theorem fTm_eq (x : Tm) (k : Tm → β) : fTm x k = k x := by
  cases x <;> simp only [fTm, fNat_eq]

theorem fEl_eq (a : El) (k : El → β) : fEl a k = k a :=
  fList_eq (fPair_eq (fList_eq fInt_eq) (fList_eq fInt_eq)) a k

/-- `k N`, the kernel evaluating `N` first. -/
def fNt : Nt → (Nt → β) → β := fList (fPair fEl (fList (fPair fTm fTm)))

theorem fTab_eq (T : Tab) (k : Tab → β) : fTab T k = k T :=
  fList_eq (fPair_eq fEl_eq (fList_eq fTm_eq)) T k

theorem fNt_eq (N : Nt) (k : Nt → β) : fNt N k = k N :=
  fList_eq (fPair_eq fEl_eq (fList_eq (fPair_eq fTm_eq fTm_eq))) N k

/-- `k (ins r T)`. -/
def insK (r : El × Pat) : Tab → (Tab → β) → β
  | [], k => k [r]
  | q :: T, k => if q.2 = r.2 then fEl (add r.1 q.1) fun c => k ((c, q.2) :: T)
    else insK r T fun T => k (q :: T)

theorem insK_eq (r : El × Pat) : ∀ (T : Tab) (k : Tab → β), insK r T k = k (ins r T)
  | [], _ => rfl
  | q :: T, k => by
    rw [insK, ins]
    split_ifs
    · rw [fEl_eq]
    · rw [insK_eq r T]

/-- `k (unis p l)`. -/
def unisK : Pat → List Eqn → (Option Pat → β) → β
  | p, [], k => k (some p)
  | p, e :: l, k => match uni p e.1 e.2 with
    | none => k none
    | some q => fList fTm q fun q => unisK q l k

theorem unisK_eq : ∀ (l : List Eqn) (p : Pat) (k : Option Pat → β), unisK p l k = k (unis p l)
  | [], _, _ => rfl
  | e :: l, p, k => by
    rw [unisK, unis]
    cases uni p e.1 e.2 with
    | none => rfl
    | some q => exact (fList_eq fTm_eq q _).trans (unisK_eq l q k)

/-- `k (insA S (mulR phi r N))`. -/
def mulRK (phi : List ℤ) (r : El × Pat) : Nt → Tab → (Tab → β) → β
  | [], S, k => k S
  | q :: N, S, k => unisK r.2 q.2 fun o => match o with
    | none => mulRK phi r N S k
    | some p => fEl (mul phi r.1 q.1) fun c => insK (c, p) S fun S => mulRK phi r N S k

theorem mulRK_eq (phi : List ℤ) (r : El × Pat) : ∀ (N : Nt) (S : Tab) (k : Tab → β),
    mulRK phi r N S k = k (insA S (mulR phi r N))
  | [], _, _ => rfl
  | q :: N, S, k => by
    rw [mulRK, unisK_eq]
    cases h : unis r.2 q.2 with
    | none =>
      have : mulR phi r (q :: N) = mulR phi r N := by simp [mulR, h]
      rw [this]; exact mulRK_eq phi r N S k
    | some p =>
      have : mulR phi r (q :: N) = (mul phi r.1 q.1, p) :: mulR phi r N := by simp [mulR, h]
      rw [this, insA]
      exact (fEl_eq _ _).trans ((insK_eq _ _ _).trans (mulRK_eq phi r N _ k))

theorem insA_append (A B : Tab) : ∀ S : Tab, insA S (A ++ B) = insA (insA S A) B := by
  induction A with
  | nil => exact fun _ => rfl
  | cons r A ih => exact fun S => ih _

/-- `k (nonz (insA S (T.flatMap (mulR phi · N))))`. -/
def mulNK (phi : List ℤ) (N : Nt) : Tab → Tab → (Tab → β) → β
  | [], S, k => fTab (nonz S) k
  | r :: T, S, k => mulRK phi r N S fun S => mulNK phi N T S k

theorem mulNK_eq (phi : List ℤ) (N : Nt) : ∀ (T S : Tab) (k : Tab → β),
    mulNK phi N T S k = k (nonz (insA S (T.flatMap fun r => mulR phi r N)))
  | [], S, k => by rw [mulNK, fTab_eq]; rfl
  | r :: T, S, k => by
    rw [mulNK, mulRK_eq, mulNK_eq phi N T, List.flatMap_cons, insA_append]

/-- `k (dropL phi dE T)`, `S` the terms before. -/
def dropLK (phi : List ℤ) (e : El) : Tab → Tab → (Tab → β) → β
  | [], S, k => fTab (nonz S) k
  | r :: T, S, k => fPair fEl (fList fTm)
      (if r.2.at (r.2.length - 1) = .v (r.2.length - 1) then mul phi r.1 e else r.1, r.2.dropLast)
      fun r => insK r S fun S => dropLK phi e T S k

theorem dropLK_eq (phi : List ℤ) (e : El) : ∀ (T S : Tab) (k : Tab → β),
    dropLK phi e T S k = k (nonz (insA S (T.map fun r =>
      (if r.2.at (r.2.length - 1) = .v (r.2.length - 1) then mul phi r.1 e else r.1,
        r.2.dropLast))))
  | [], S, k => by rw [dropLK, fTab_eq]; rfl
  | r :: T, S, k => by
    rw [dropLK, fPair_eq fEl_eq (fList_eq fTm_eq), insK_eq, dropLK_eq phi e T]; rfl

/-- `k (dropN phi dE n T)`. -/
def dropNK (phi : List ℤ) (e : El) : ℕ → Tab → (Tab → β) → β
  | 0, T, k => k T
  | n + 1, T, k => dropLK phi e T [] fun T => dropNK phi e n T k

theorem dropNK_eq (phi : List ℤ) (e : El) : ∀ (n : ℕ) (T : Tab) (k : Tab → β),
    dropNK phi e n T k = k (dropN phi e n T)
  | 0, _, _ => rfl
  | n + 1, T, k => by rw [dropNK, dropLK_eq, dropNK_eq phi e n]; rfl

end force

/-- The place among three cuts of the legs of the copies so far. -/
def pre (w i : ℕ) : ℕ := if i < w then i else i + w

/-- The place among three cuts of the legs of the next copy. -/
def nxt (w i : ℕ) : ℕ := if i < w then 2 * w + i else i

/-- The place of the legs of the outside before the cuts. -/
def out (w nb i : ℕ) : ℕ := if i < 2 * w then nb + i else i - 2 * w

/-- `k (grow phi w T M)`, `N` the table `T` as equations. -/
def growK {β : Type} (phi : List ℤ) (w : ℕ) (N : Nt) (M : Tab) (k : Tab → β) : β :=
  fNt (toNt (pre w) M) fun M => mulNK phi M [(cst 1, top (2 * w + w))] [] fun A =>
    mulNK phi N A [] fun B => dropNK phi dE w B k

/-- `k (close phi w nb O M)`, `N` the table `O` as equations. -/
def closeK {β : Type} (phi : List ℤ) (w nb : ℕ) (N : Nt) (M : Tab) (k : Tab → β) : β :=
  mulNK phi N [(cst 1, top (nb + (w + w)))] [] fun A =>
    fNt (toNt (fun i => nb + i) M) fun M => mulNK phi M A [] fun B => dropNK phi dE (w + w) B k

theorem growK_eq {β : Type} (phi : List ℤ) (w : ℕ) (T M : Tab) (k : Tab → β) :
    growK phi w (toNt (nxt w) T) M k = k (grow phi w T M) := by
  rw [growK, fNt_eq, mulNK_eq, mulNK_eq, dropNK_eq]; rfl

theorem closeK_eq {β : Type} (phi : List ℤ) (w nb : ℕ) (O M : Tab) (k : Tab → β) :
    closeK phi w nb (toNt (out w nb) O) M k = k (close phi w nb O M) := by
  rw [closeK, mulNK_eq, fNt_eq, mulNK_eq, dropNK_eq]; rfl

/-- `k` copies more. -/
def growN (phi : List ℤ) (w : ℕ) (T : Tab) : ℕ → Tab → Tab
  | 0, M => M
  | k + 1, M => growN phi w T k (grow phi w T M)

/-- `k (growN phi w T n M)`, `N` the table `T` as equations. -/
def growNK {β : Type} (phi : List ℤ) (w : ℕ) (N : Nt) : ℕ → Tab → (Tab → β) → β
  | 0, M, k => k M
  | n + 1, M, k => growK phi w N M fun M => growNK phi w N n M k

theorem growNK_eq {β : Type} (phi : List ℤ) (w : ℕ) (T : Tab) : ∀ (n : ℕ) (M : Tab) (k : Tab → β),
    growNK phi w (toNt (nxt w) T) n M k = k (growN phi w T n M)
  | 0, _, _ => rfl
  | n + 1, M, k => by rw [growNK, growK_eq, growNK_eq phi w T n]; rfl

/-- The patterns `b` hold no copy, and one copy more stays among them. -/
def closed (phi : List ℤ) (lo : ℕ) (x : Tb) (b : List Pat) : Bool :=
  decide (diag x.w ∈ b) && b.all fun p => decide (Inv lo (x.w + x.w) p) &&
    (grow phi x.w x.T [(cst 1, p)]).all fun r => isZ phi r.1 || decide (r.2 ∈ b)

/-- `T` times the number `a`. -/
def scT (phi : List ℤ) (a : El) (T : Tab) : Tab := T.map fun r => (mul phi a r.1, r.2)

/-- The linear map with the values `f` of the patterns, at `M`. -/
def lin (phi : List ℤ) (f : Pat → Tab) (M : Tab) : Tab :=
  norm (M.flatMap fun r => scT phi r.1 (f r.2))

/-- A pattern times the copies of one count. -/
def Tb.g (phi : List ℤ) (x : Tb) (p : Pat) : Tab := growN phi x.w x.T x.c.a [(cst 1, p)]

/-- The outside with a pattern for the copies. -/
def Tb.h (phi : List ℤ) (nb : ℕ) (x : Tb) (p : Pat) : Tab := close phi x.w nb x.O [(cst 1, p)]

/-- Two sides agree at the next `k` counts from the copies `M` and `N` and the scalars `s`, `t`. -/
def runP (phi : List ℤ) (nb : ℕ) (l r : Tb) : ℕ → Tab → Tab → El × ℕ → El × ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, M, N, s, t =>
    ((norm (scT phi (scl t.2 s.1) (lin phi (l.h phi nb) M) ++
      scT phi (scl (-(s.2 : ℤ)) t.1) (lin phi (r.h phi nb) N))).all fun x => isZ phi x.1) &&
    runP phi nb l r k (lin phi (l.g phi) M) (lin phi (r.g phi) N)
      (mul phi s.1 l.c.g1.1, s.2 * l.c.g1.2) (mul phi t.1 r.c.g1.1, t.2 * r.c.g1.2)

/-- Two sides agree at as many counts as both bases have patterns. -/
def agreeU (phi : List ℤ) (lo nb : ℕ) (l r : Tb) (bl br : List Pat) : Bool :=
  closed phi lo l bl && closed phi lo r br &&
  decide (0 < l.c.g0.2 ∧ 0 < l.c.g1.2 ∧ 0 < r.c.g0.2 ∧ 0 < r.c.g1.2) &&
  runP phi nb l r (bl.length + br.length) (growN phi l.w l.T l.c.b [(cst 1, diag l.w)])
    (growN phi r.w r.T r.c.b [(cst 1, diag r.w)]) l.c.g0 r.c.g0

/-- The equations of a copy and of the outside, and the wires of the cut. -/
structure Ts where
  T : Nt
  O : Nt
  w : ℕ
  c : Cn

/-- The tables of a side as equations. -/
def Tb.ts (nb : ℕ) (x : Tb) : Ts := ⟨toNt (nxt x.w) x.T, toNt (out x.w nb) x.O, x.w, x.c⟩

/-- `closed`, each table evaluated once. -/
def closedK (phi : List ℤ) (lo : ℕ) (x : Ts) (b : List Pat) : Bool :=
  decide (diag x.w ∈ b) && b.all fun p => decide (Inv lo (x.w + x.w) p) &&
    growK phi x.w x.T [(cst 1, p)] fun M => M.all fun r => isZ phi r.1 || decide (r.2 ∈ b)

/-- `k (insA S (scT phi a T))`. -/
def scK {β : Type} (phi : List ℤ) (a : El) : Tab → Tab → (Tab → β) → β
  | [], S, k => k S
  | x :: T, S, k => fEl (mul phi a x.1) fun c => insK (c, x.2) S fun S => scK phi a T S k

theorem scK_eq {β : Type} (phi : List ℤ) (a : El) : ∀ (T S : Tab) (k : Tab → β),
    scK phi a T S k = k (insA S (scT phi a T))
  | [], _, _ => rfl
  | x :: T, S, k => by rw [scK, fEl_eq, insK_eq, scK_eq phi a T]; rfl

/-- `f p`, read from the list `R` of values where `p` is there. -/
def look (f : Pat → Tab) : List (Pat × Tab) → Pat → Tab
  | [], p => f p
  | q :: R, p => if q.1 = p then q.2 else look f R p

theorem look_eq (f : Pat → Tab) (p : Pat) : ∀ b : List Pat,
    look f (b.map fun q => (q, f q)) p = f p
  | [] => rfl
  | q :: b => by
    rw [List.map_cons, look]
    split_ifs with h
    · exact congrArg f h
    · exact look_eq f p b

/-- `k (nonz (insA S (M.flatMap fun r => scT phi r.1 (f r.2))))`, `R` values of `f`. -/
def linK {β : Type} (phi : List ℤ) (f : Pat → Tab) (R : List (Pat × Tab)) :
    Tab → Tab → (Tab → β) → β
  | [], S, k => fTab (nonz S) k
  | r :: M, S, k => scK phi r.1 (look f R r.2) S fun S => linK phi f R M S k

theorem linK_eq {β : Type} (phi : List ℤ) (f : Pat → Tab) (b : List Pat) :
    ∀ (M S : Tab) (k : Tab → β), linK phi f (b.map fun q => (q, f q)) M S k =
      k (nonz (insA S (M.flatMap fun r => scT phi r.1 (f r.2))))
  | [], S, k => by rw [linK, fTab_eq]; rfl
  | r :: M, S, k => by
    rw [linK, scK_eq, look_eq, linK_eq phi f b M, List.flatMap_cons, insA_append]

/-- `k (b.map fun p => (p, f p))`, `g p k` being `k (f p)`. -/
def mapK {β : Type} (g : Pat → (Tab → β) → β) : List Pat → (List (Pat × Tab) → β) → β
  | [], k => k []
  | p :: b, k => g p fun T => mapK g b fun R => k ((p, T) :: R)

theorem mapK_eq {β : Type} {g : Pat → (Tab → β) → β} {f : Pat → Tab}
    (h : ∀ p k, g p k = k (f p)) : ∀ (b : List Pat) (k : List (Pat × Tab) → β),
      mapK g b k = k (b.map fun p => (p, f p))
  | [], _ => rfl
  | p :: b, k => by rw [mapK, h, mapK_eq h b]; rfl

/-- The values of a side at patterns: the copies `G` and the outside `H`. -/
structure Act where
  G : List (Pat × Tab)
  H : List (Pat × Tab)

/-- `k` of the values of a side at the patterns `b`. -/
def actK {β : Type} (phi : List ℤ) (nb : ℕ) (x : Ts) (b : List Pat) (k : Act → β) : β :=
  mapK (fun p k => growNK phi x.w x.T x.c.a [(cst 1, p)] k) b fun G =>
    mapK (fun p k => closeK phi x.w nb x.O [(cst 1, p)] k) b fun H => k ⟨G, H⟩

/-- The values of a side at the patterns `b`. -/
def Tb.act (phi : List ℤ) (nb : ℕ) (x : Tb) (b : List Pat) : Act :=
  ⟨b.map fun p => (p, x.g phi p), b.map fun p => (p, x.h phi nb p)⟩

theorem actK_eq {β : Type} (phi : List ℤ) (nb : ℕ) (x : Tb) (b : List Pat) (k : Act → β) :
    actK phi nb (x.ts nb) b k = k (x.act phi nb b) :=
  (mapK_eq (f := x.g phi) (fun _ k => growNK_eq phi x.w x.T x.c.a _ k) b _).trans
    (mapK_eq (f := x.h phi nb) (fun _ k => closeK_eq phi x.w nb x.O _ k) b _)

/-- `runP` with the values `u` and `v` of the sides at patterns. -/
def runK (phi : List ℤ) (nb : ℕ) (l r : Tb) (u v : Act) :
    ℕ → Tab → Tab → El × ℕ → El × ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, M, N, s, t =>
    (linK phi (l.h phi nb) u.H M [] fun A => linK phi (r.h phi nb) v.H N [] fun B =>
      fEl (scl t.2 s.1) fun a => fEl (scl (-(s.2 : ℤ)) t.1) fun b =>
        scK phi a A [] fun S => scK phi b B S fun S => (nonz S).all fun x => isZ phi x.1) &&
    linK phi (l.g phi) u.G M [] fun M => linK phi (r.g phi) v.G N [] fun N =>
      fPair fEl fNat (mul phi s.1 l.c.g1.1, s.2 * l.c.g1.2) fun s =>
        fPair fEl fNat (mul phi t.1 r.c.g1.1, t.2 * r.c.g1.2) fun t => runK phi nb l r u v k M N s t

/-- `agreeU`, each table evaluated once. -/
def agreeT (phi : List ℤ) (lo nb : ℕ) (l r : Tb) (bl br : List Pat) : Bool :=
  fNat l.w fun w => fNat r.w fun w' => fTab l.T fun lT => fTab l.O fun lO =>
    fTab r.T fun rT => fTab r.O fun rO => fNt (toNt (nxt w) lT) fun lT =>
      fNt (toNt (out w nb) lO) fun lO => fNt (toNt (nxt w') rT) fun rT =>
        fNt (toNt (out w' nb) rO) fun rO =>
          closedK phi lo ⟨lT, lO, w, l.c⟩ bl && closedK phi lo ⟨rT, rO, w', r.c⟩ br &&
          decide (0 < l.c.g0.2 ∧ 0 < l.c.g1.2 ∧ 0 < r.c.g0.2 ∧ 0 < r.c.g1.2) &&
          growNK phi w lT l.c.b [(cst 1, diag w)] fun M =>
            growNK phi w' rT r.c.b [(cst 1, diag w')] fun N =>
              actK phi nb ⟨lT, lO, w, l.c⟩ bl fun u => actK phi nb ⟨rT, rO, w', r.c⟩ br fun v =>
                runK phi nb l r u v (bl.length + br.length) M N l.c.g0 r.c.g0

theorem closedK_eq (phi : List ℤ) (lo nb : ℕ) (x : Tb) (b : List Pat) :
    closedK phi lo (x.ts nb) b = closed phi lo x b := by
  simp only [closedK, closed, Tb.ts, growK_eq]
  rfl

theorem runK_eq (phi : List ℤ) (nb : ℕ) (l r : Tb) (bl br : List Pat) :
    ∀ (k : ℕ) (M N : Tab) (s t : El × ℕ),
      runK phi nb l r (l.act phi nb bl) (r.act phi nb br) k M N s t = runP phi nb l r k M N s t
  | 0, _, _, _, _ => rfl
  | k + 1, M, N, s, t => by
    rw [runK, runP, ← runK_eq phi nb l r bl br k, norm, insA_append]
    simp only [Tb.act, linK_eq, fEl_eq, scK_eq, fPair_eq fEl_eq fNat_eq]
    rfl

theorem agreeT_eq (phi : List ℤ) (lo nb : ℕ) (l r : Tb) (bl br : List Pat) :
    agreeT phi lo nb l r bl br = agreeU phi lo nb l r bl br := by
  rw [agreeU, ← closedK_eq phi lo nb l, ← closedK_eq phi lo nb r, ← runK_eq phi nb l r bl br]
  simp only [agreeT, fNat_eq, fTab_eq, fNt_eq, growNK_eq]
  exact congrArg₂ (· && ·) rfl
    ((actK_eq phi nb l bl _).trans (actK_eq phi nb r br _))

section sound

variable {d : ℕ} [NeZero d] {gs : List ℝ} {C : Cal} {lo : ℕ} {z : ℂ} {vs : List ℂ} {phi : List ℤ}

omit [NeZero d] in
theorem tv_sc (hz : cvz z phi = 0) (hx : ∀ x ∈ vs, x ≠ 0) (a : El) (T : Tab) (ρ : List ℕ) :
    tv z vs (scT phi a T) ρ = ev z vs a * tv z vs T ρ := by
  induction T with
  | nil => simp [scT, tv]
  | cons r T ih =>
    have : scT phi a (r :: T) = (mul phi a r.1, r.2) :: scT phi a T := rfl
    rw [this, tv_cons, ih, tv_cons, ev_mul hz hx]; ring

omit [NeZero d] in
theorem tv_isZ (hz : cvz z phi = 0) {T : Tab} (h : (T.all fun x => isZ phi x.1) = true)
    (ρ : List ℕ) : tv z vs T ρ = 0 := by
  induction T with
  | nil => simp [tv]
  | cons r T ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [tv_cons, ih h.2, ev_isZ hz h.1]; ring

/-- The number `s` over its denominator. -/
noncomputable abbrev qv (z : ℂ) (vs : List ℂ) (s : El × ℕ) : ℂ := ev z vs s.1 / s.2

section steps

variable (hz : cvz z phi = 0) (hx : ∀ x ∈ vs, x ≠ 0) (hd : lo ≤ d) (he : ev z vs dE = d)

include hz hx hd he

omit [NeZero d] in
theorem growN_spec {w : ℕ} {T : Tab} (hT : TInv lo (w + w) T) : ∀ (k : ℕ) {M : Tab},
    TInv lo (w + w) M → TInv lo (w + w) (growN phi w T k M) ∧
      vt w d z vs (growN phi w T k M) = (fm w d (vt w d z vs T) ^ k) (vt w d z vs M)
  | 0, M, hM => ⟨hM, by simp [growN]⟩
  | k + 1, M, hM => by
    obtain ⟨g1, g2⟩ := grow_spec hz hx hd he hT hM
    obtain ⟨i1, i2⟩ := growN_spec hT k g1
    exact ⟨i1, by rw [growN, i2, g2, pow_succ, Module.End.mul_apply]⟩

omit [NeZero d] hx hd he hz in
theorem vt_nil (w : ℕ) : vt w d z vs [] = 0 := by funext a c; simp [vt, cutf, tv]

omit [NeZero d] hx hd he hz in
theorem vt_cons (w : ℕ) (r : El × Pat) (M : Tab) : vt w d z vs (r :: M) =
    ev z vs r.1 • vt w d z vs [(cst 1, r.2)] + vt w d z vs M := by
  funext a c
  simp only [vt, cutf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [tv_cons, tv_cons, ev_cst]; simp [tv]
  · simp

omit [NeZero d] hd he in
theorem lin_cons (f : Pat → Tab) (r : El × Pat) (M : Tab) (ρ : List ℕ) :
    tv z vs (lin phi f (r :: M)) ρ = ev z vs r.1 * tv z vs (f r.2) ρ + tv z vs (lin phi f M) ρ := by
  rw [lin, lin, tv_norm, tv_norm, List.flatMap_cons, tv_append, tv_sc hz hx]

omit [NeZero d] in
theorem copy_spec {x : Tb} (hT : TInv lo (x.w + x.w) x.T) : ∀ {M : Tab},
    TInv lo (x.w + x.w) M → TInv lo (x.w + x.w) (lin phi (x.g phi) M) ∧
      vt x.w d z vs (lin phi (x.g phi) M) =
        (fm x.w d (vt x.w d z vs x.T) ^ x.c.a) (vt x.w d z vs M) := by
  have one : ∀ {M : Tab}, TInv lo (x.w + x.w) M → ∀ r ∈ M,
      TInv lo (x.w + x.w) [((cst 1 : El), r.2)] := by
    intro M hM r hr q hq
    rw [List.mem_singleton] at hq; rw [hq]; exact hM r hr
  intro M hM
  constructor
  · refine norm_inv fun q hq => ?_
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    exact (growN_spec hz hx hd he hT x.c.a (one hM r hr)).1 y hy
  · induction M with
    | nil => rw [vt_nil, map_zero]; exact vt_nil _
    | cons r M ih =>
      have e : vt x.w d z vs (lin phi (x.g phi) (r :: M)) =
          ev z vs r.1 • vt x.w d z vs (x.g phi r.2) + vt x.w d z vs (lin phi (x.g phi) M) := by
        funext a c
        simp only [vt, cutf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · exact lin_cons hz hx _ r M _
        · simp
      rw [e, vt_cons, map_add, map_smul, ih fun q hq => hM q (List.mem_cons_of_mem _ hq), Tb.g,
        (growN_spec hz hx hd he hT x.c.a (one hM r List.mem_cons_self)).2]

omit [NeZero d] in
theorem end_spec {nb : ℕ} {x : Tb} (hO : TInv lo (2 * x.w + nb) x.O) {ρ : List ℕ}
    (hρ : ρ ∈ Cs nb d) : ∀ {M : Tab}, TInv lo (x.w + x.w) M →
      tv z vs (lin phi (x.h phi nb) M) ρ =
        fo x.w nb d (fun a x_1 => tv z vs x.O (a ++ x_1)) (vt x.w d z vs M) ρ := by
  intro M hM
  induction M with
  | nil => rw [vt_nil, map_zero]; simp [lin, norm, insA, nonz, tv]
  | cons r M ih =>
    have hi : TInv lo (x.w + x.w) [((cst 1 : El), r.2)] := fun q hq => by
      rw [List.mem_singleton] at hq; rw [hq]; exact hM r List.mem_cons_self
    rw [lin_cons hz hx, ih fun q hq => hM q (List.mem_cons_of_mem _ hq), vt_cons, map_add,
      map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tb.h, close_spec hz hx hd he hO hi hρ]

omit [NeZero d] in
theorem run_sound {nb : ℕ} {l r : Tb} (lT : TInv lo (l.w + l.w) l.T) (rT : TInv lo (r.w + r.w) r.T)
    (lO : TInv lo (2 * l.w + nb) l.O) (rO : TInv lo (2 * r.w + nb) r.O) (l1 : 0 < l.c.g1.2)
    (r1 : 0 < r.c.g1.2) : ∀ (k : ℕ) (M N : Tab) (s t : El × ℕ), TInv lo (l.w + l.w) M →
      TInv lo (r.w + r.w) N → 0 < s.2 → 0 < t.2 → runP phi nb l r k M N s t = true →
      ∀ j < k, ∀ x ∈ Cs nb d,
        qv z vs s * qv z vs l.c.g1 ^ j * fo l.w nb d (fun a x => tv z vs l.O (a ++ x))
          ((fm l.w d (vt l.w d z vs l.T) ^ (l.c.a * j)) (vt l.w d z vs M)) x =
        qv z vs t * qv z vs r.c.g1 ^ j * fo r.w nb d (fun a x => tv z vs r.O (a ++ x))
          ((fm r.w d (vt r.w d z vs r.T) ^ (r.c.a * j)) (vt r.w d z vs N)) x
  | 0, _, _, _, _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, M, N, s, t, hM, hN, hs, ht, h, j, hj => by
    intro x xs'
    rw [runP, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have e := tv_isZ (vs := vs) hz h.1 x
      rw [tv_norm, tv_append, tv_sc hz hx, tv_sc hz hx, ev_scl, ev_scl,
        end_spec hz hx hd he lO xs' hM, end_spec hz hx hd he rO xs' hN] at e
      have hs' : (s.2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have ht' : (t.2 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      simp only [Nat.mul_zero, pow_zero, Module.End.one_apply, mul_one, qv]
      push_cast at e
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hs' ht']
      linear_combination e
    | succ j =>
      obtain ⟨m1, m2⟩ := copy_spec hz hx hd he lT hM
      obtain ⟨n1, n2⟩ := copy_spec hz hx hd he rT hN
      have next := run_sound lT rT lO rO l1 r1 k _ _ _ _ m1 n1 (Nat.mul_pos hs l1)
        (Nat.mul_pos ht r1) h.2 j (by omega) x xs'
      rw [m2, n2, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add] at next
      have q : ∀ (s g : El × ℕ), qv z vs (mul phi s.1 g.1, s.2 * g.2) = qv z vs s * qv z vs g := by
        intro s g
        simp only [qv, ev_mul hz hx, Nat.cast_mul]
        rw [mul_div_mul_comm]
      rw [q, q] at next
      rw [Nat.mul_succ, Nat.mul_succ, pow_succ', pow_succ']
      linear_combination next

omit [NeZero d] hx hd he hz in
/-- A functional that is 0 on the first `|S|` powers is 0 on all, `S` spanning an invariant space. -/
theorem span_powers {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] V) (φ : V →ₗ[ℂ] W) (S : List V) (hf : ∀ s ∈ S, f s ∈ Submodule.span ℂ {x | x ∈ S})
    {v : V} (hv : v ∈ Submodule.span ℂ {x | x ∈ S}) (h : ∀ n < S.length, φ ((f ^ n) v) = 0)
    (n : ℕ) : φ ((f ^ n) v) = 0 := by
  classical
  set U := Submodule.span ℂ {x | x ∈ S} with hU
  have hfin : {x | x ∈ S}.Finite := S.finite_toSet
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hfin
  have hr : Module.finrank ℂ U ≤ S.length := by
    have h1 := finrank_span_finset_le_card (R := ℂ) S.toFinset
    have h2 : (S.toFinset : Set V) = {x | x ∈ S} := by ext; simp
    rw [h2] at h1
    exact h1.trans S.toFinset_card_le
  have hfU : ∀ x ∈ U, f x ∈ U := by
    intro x hx
    have : U ≤ U.comap f := Submodule.span_le.2 fun s hs => hf s hs
    exact this hx
  let g : U →ₗ[ℂ] U := f.restrict hfU
  have hg : ∀ m, ((g ^ m) ⟨v, hv⟩ : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  rw [← hg, LinearMap.pow_eq_aeval_mod_charpoly]
  set p := (Polynomial.X ^ n %ₘ g.charpoly) with hp
  by_cases h0 : p = 0
  · simp [h0]
  have hdeg : p.natDegree < Module.finrank ℂ U := by
    rw [← LinearMap.charpoly_natDegree g]
    exact Polynomial.natDegree_lt_natDegree h0
      (Polynomial.degree_modByMonic_lt _ (LinearMap.charpoly_monic g))
  rw [Polynomial.aeval_eq_sum_range' hdeg, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, map_smul, hg,
    h m ((Finset.mem_range.1 hm).trans_le hr), smul_zero]

/-- The patterns of a basis as values. -/
noncomputable def bas (w d : ℕ) (z : ℂ) (vs : List ℂ) (b : List Pat) : List V :=
  b.map fun p => vt w d z vs [(cst 1, p)]

omit [NeZero d] hx hd he hz in
theorem vt_span {w : ℕ} {b : List Pat} {M : Tab}
    (h : ∀ r ∈ M, ev z vs r.1 = 0 ∨ r.2 ∈ b) :
    vt w d z vs M ∈ Submodule.span ℂ {x | x ∈ bas w d z vs b} := by
  induction M with
  | nil =>
    have : vt w d z vs [] = 0 := by funext a c; simp [vt, cutf, tv]
    rw [this]; exact Submodule.zero_mem _
  | cons r M ih =>
    have : vt w d z vs (r :: M) = ev z vs r.1 • vt w d z vs [(cst 1, r.2)] + vt w d z vs M := by
      funext a c
      simp only [vt, cutf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [tv_cons, tv_cons, ev_cst]; simp [tv]
      · simp
    rw [this]
    refine add_mem ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h r List.mem_cons_self with h0 | h0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨r.2, h0, rfl⟩))

omit [NeZero d] in
theorem closed_spec {x : Tb} {b : List Pat} (hT : TInv lo (x.w + x.w) x.T)
    (h : closed phi lo x b = true) (k : ℕ) {u : V}
    (hu : u ∈ Submodule.span ℂ {y | y ∈ bas x.w d z vs b}) :
    (fm x.w d (vt x.w d z vs x.T) ^ k) u ∈ Submodule.span ℂ {y | y ∈ bas x.w d z vs b} := by
  rw [closed, Bool.and_eq_true, List.all_eq_true] at h
  have one : ∀ u ∈ Submodule.span ℂ {y | y ∈ bas x.w d z vs b},
      fm x.w d (vt x.w d z vs x.T) u ∈ Submodule.span ℂ {y | y ∈ bas x.w d z vs b} := by
    intro u hu
    refine (Submodule.span_le (p := (Submodule.span ℂ {y | y ∈ bas x.w d z vs b}).comap
      (fm x.w d (vt x.w d z vs x.T)))).2 ?_ hu
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    have := h.2 p hp
    rw [Bool.and_eq_true, List.all_eq_true] at this
    have hi : TInv lo (x.w + x.w) [((cst 1 : El), p)] := fun r hr => by
      rw [List.mem_singleton] at hr; rw [hr]; exact of_decide_eq_true this.1
    change fm x.w d (vt x.w d z vs x.T) (vt x.w d z vs [(cst 1, p)]) ∈
      Submodule.span ℂ {y | y ∈ bas x.w d z vs b}
    rw [← (grow_spec hz hx hd he hT hi).2]
    exact vt_span fun r hr => (Bool.or_eq_true _ _ ▸ this.2 r hr).imp (ev_isZ hz)
      of_decide_eq_true
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact one _ ih

omit [NeZero d] in
/-- Two sides that pass `agreeT` have the same value at every count. -/
theorem agree_all {nb : ℕ} {l r : Tb} (lT : TInv lo (l.w + l.w) l.T)
    (rT : TInv lo (r.w + r.w) r.T) (lO : TInv lo (2 * l.w + nb) l.O)
    (rO : TInv lo (2 * r.w + nb) r.O) {bl br : List Pat}
    (h : agreeT phi lo nb l r bl br = true) (n : ℕ) {x : List ℕ} (hs : x ∈ Cs nb d) :
    qv z vs l.c.g0 * qv z vs l.c.g1 ^ n * fo l.w nb d (fun a x => tv z vs l.O (a ++ x))
        ((fm l.w d (vt l.w d z vs l.T) ^ (l.c.a * n + l.c.b)) (vt l.w d z vs [(cst 1, diag l.w)])) x =
      qv z vs r.c.g0 * qv z vs r.c.g1 ^ n * fo r.w nb d (fun a x => tv z vs r.O (a ++ x))
        ((fm r.w d (vt r.w d z vs r.T) ^ (r.c.a * n + r.c.b))
          (vt r.w d z vs [(cst 1, diag r.w)])) x := by
  simp only [agreeT_eq, agreeU, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hr⟩, l0, l1, r0, r1⟩, hrun⟩ := h
  have start : ∀ {x : Tb} {b : List Pat}, closed phi lo x b = true →
      diag x.w ∈ b ∧ TInv lo (x.w + x.w) [((cst 1 : El), diag x.w)] := by
    intro x b h
    rw [closed, Bool.and_eq_true, List.all_eq_true] at h
    have m := of_decide_eq_true h.1
    have := h.2 _ m
    rw [Bool.and_eq_true] at this
    exact ⟨m, fun r hr => by rw [List.mem_singleton] at hr; rw [hr]; exact of_decide_eq_true this.1⟩
  obtain ⟨dl, il⟩ := start hl
  obtain ⟨dr, ir⟩ := start hr
  obtain ⟨m1, m2⟩ := growN_spec hz hx hd he lT l.c.b il
  obtain ⟨n1, n2⟩ := growN_spec hz hx hd he rT r.c.b ir
  have R := run_sound hz hx hd he lT rT lO rO l1 r1 _ _ _ _ _ m1 n1 l0 r0 hrun
  rw [m2, n2] at R
  set A := fm l.w d (vt l.w d z vs l.T) with hA
  set B := fm r.w d (vt r.w d z vs r.T) with hB
  set u := (A ^ l.c.b) (vt l.w d z vs [(cst 1, diag l.w)]) with hu
  set v := (B ^ r.c.b) (vt r.w d z vs [(cst 1, diag r.w)]) with hv
  let f : (V × V) →ₗ[ℂ] (V × V) := LinearMap.prodMap (qv z vs l.c.g1 • A ^ l.c.a)
    (qv z vs r.c.g1 • B ^ r.c.a)
  let φ : (V × V) →ₗ[ℂ] (List ℕ → ℂ) :=
    (qv z vs l.c.g0 • fo l.w nb d (fun a x => tv z vs l.O (a ++ x))) ∘ₗ LinearMap.fst ℂ _ _ -
      (qv z vs r.c.g0 • fo r.w nb d (fun a x => tv z vs r.O (a ++ x))) ∘ₗ LinearMap.snd ℂ _ _
  have fv : ∀ p q, f (p, q) =
      (qv z vs l.c.g1 • (A ^ l.c.a) p, qv z vs r.c.g1 • (B ^ r.c.a) q) := fun _ _ => rfl
  have φv : ∀ p q x, φ (p, q) x =
      qv z vs l.c.g0 * fo l.w nb d (fun a x => tv z vs l.O (a ++ x)) p x -
        qv z vs r.c.g0 * fo r.w nb d (fun a x => tv z vs r.O (a ++ x)) q x := fun _ _ _ => rfl
  have fp : ∀ j, (f ^ j) (u, v) =
      (qv z vs l.c.g1 ^ j • (A ^ (l.c.a * j)) u, qv z vs r.c.g1 ^ j • (B ^ (r.c.a * j)) v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, fv, map_smul, map_smul, smul_smul, smul_smul,
        ← Module.End.mul_apply (A ^ l.c.a) (A ^ (l.c.a * j)),
        ← Module.End.mul_apply (B ^ r.c.a) (B ^ (r.c.a * j)),
        ← pow_add, ← pow_add, ← pow_succ', ← pow_succ', Nat.mul_succ, Nat.mul_succ,
        Nat.add_comm l.c.a, Nat.add_comm r.c.a]
  have val : ∀ j x, φ ((f ^ j) (u, v)) x =
      qv z vs l.c.g0 * qv z vs l.c.g1 ^ j * fo l.w nb d (fun a x => tv z vs l.O (a ++ x))
        ((A ^ (l.c.a * j)) u) x -
      qv z vs r.c.g0 * qv z vs r.c.g1 ^ j * fo r.w nb d (fun a x => tv z vs r.O (a ++ x))
        ((B ^ (r.c.a * j)) v) x := by
    intro j x
    rw [fp, φv, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have zero : ∀ j < bl.length + br.length, φ ((f ^ j) (u, v)) = 0 := by
    intro j hj
    funext x
    by_cases hx' : x ∈ Cs nb d
    · rw [val, R j hj x hx', sub_self]; rfl
    · have off : ∀ (w : ℕ) (O M : V), fo w nb d O M x = 0 := fun w O M => by
        rw [fo_apply, ite_eq_right hx']
      rw [val, off, off]; simp
  set S : List (V × V) := (bas l.w d z vs bl).map (fun y => (y, 0)) ++
    (bas r.w d z vs br).map (fun y => (0, y)) with hS
  have inl : ∀ y ∈ Submodule.span ℂ {y | y ∈ bas l.w d z vs bl}, ((y, 0) : V × V) ∈
      Submodule.span ℂ {y | y ∈ S} := by
    intro y hy
    have : Submodule.span ℂ {y | y ∈ bas l.w d z vs bl} ≤
        (Submodule.span ℂ {y | y ∈ S}).comap (LinearMap.inl ℂ V V) :=
      Submodule.span_le.2 fun s hs => Submodule.subset_span
        (List.mem_append_left _ (List.mem_map_of_mem hs))
    exact this hy
  have inr : ∀ y ∈ Submodule.span ℂ {y | y ∈ bas r.w d z vs br}, ((0, y) : V × V) ∈
      Submodule.span ℂ {y | y ∈ S} := by
    intro y hy
    have : Submodule.span ℂ {y | y ∈ bas r.w d z vs br} ≤
        (Submodule.span ℂ {y | y ∈ S}).comap (LinearMap.inr ℂ V V) :=
      Submodule.span_le.2 fun s hs => Submodule.subset_span
        (List.mem_append_right _ (List.mem_map_of_mem hs))
    exact this hy
  have key := span_powers f φ S (v := (u, v)) ?_ ?_ ?_ n
  · have := congrFun key x
    rw [val, Pi.zero_apply, sub_eq_zero] at this
    rw [pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply]
    exact this
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      rw [fv, map_zero, smul_zero]
      exact inl _ (Submodule.smul_mem _ _
        (closed_spec hz hx hd he lT hl _ (Submodule.subset_span hy)))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      rw [fv, map_zero, smul_zero]
      exact inr _ (Submodule.smul_mem _ _
        (closed_spec hz hx hd he rT hr _ (Submodule.subset_span hy)))
  · have hu' : u ∈ Submodule.span ℂ {y | y ∈ bas l.w d z vs bl} :=
      closed_spec hz hx hd he lT hl _ (vt_span fun r hr => by
        rw [List.mem_singleton] at hr; rw [hr]; exact .inr dl)
    have hv' : v ∈ Submodule.span ℂ {y | y ∈ bas r.w d z vs br} :=
      closed_spec hz hx hd he rT hr _ (vt_span fun r hr => by
        rw [List.mem_singleton] at hr; rw [hr]; exact .inr dr)
    have := add_mem (inl _ hu') (inr _ hv')
    rwa [Prod.mk_add_mk, add_zero, zero_add] at this
  · have : S.length = bl.length + br.length := by simp [hS, bas]
    rw [this]
    exact zero

end steps

end sound

/-! ## Families -/

/-- The tables of the family `F` with the copies and the scalar `c`. -/
def tabs (C : Cal) (F : FamDiagram) (c : Cn) : Tb where
  T := partT C F (wiresOf F true) (F.links.map (·.l2)) (F.links.map (·.l1)) F.links.length 0
    (nodesOf F true)
  O := partT C F (wiresOf F false) (F.links.map (·.e2)) (F.links.map (·.e1)) F.links.length
    F.base.bnd.length (nodesOf F false)
  w := F.links.length
  c := c

/-- `F` has one dimension, no open leg in a copy and only nodes that are read. -/
def okF (lo : ℕ) (C : Cal) (F : FamDiagram) : Bool :=
  okPt lo C F (wiresOf F true) (F.links.map (·.l2)) (F.links.map (·.l1)) F.links.length 0
    (nodesOf F true) &&
  okPt lo C F (wiresOf F false) (F.links.map (·.e2)) (F.links.map (·.e1)) F.links.length
    F.base.bnd.length (nodesOf F false) &&
  (F.base.wires.all fun w => decide (F.base.portDim w.1 = 0)) &&
  (F.links.all fun l => decide (F.base.portDim l.l1 = 0)) &&
  (F.base.bnd.all fun p => decide (F.base.portDim p = 0) && !F.base.boxed p.node)

/-- What a checked family must satisfy. -/
structure FitP (lo : ℕ) (C : Cal) (F : FamDiagram) : Prop where
  plain : Plain F
  ph : F.ph = []
  ok : okF lo C F = true
  slots : ∀ n, (F.base.SL fun _ => n) = (List.range F.base.bnd.length).map fun i => (i, [])

section family

variable {d : ℕ} [NeZero d] {gs : List ℝ} {C : Cal} {lo : ℕ}

theorem map_rep {α : Type} {l : List α} {f : α → ℕ} {c : ℕ} (h : ∀ x ∈ l, f x = c) :
    l.map f = List.replicate l.length c := by
  rw [List.eq_replicate_iff]
  exact ⟨by simp, fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact h x hx⟩

theorem partT_inv (hphi : cvz (om C.M) C.phi = 0) (hlo : lo ≤ d) {F : FamDiagram}
    {W : List (Port × Port)} {A Z : List Port} {w nb : ℕ} {l : List DNode}
    (h : okPt lo C F W A Z w nb l = true) : TInv lo (2 * w + nb) (partT C F W A Z w nb l) := by
  rw [okPt, Bool.and_eq_true] at h
  exact (dropN_spec (d := d) hphi (xs_ne ex_ne') hlo (ev_dE (gs := [])) W.length
    (prodT_spec (z := om C.M) (vs := vals d []) hphi (xs_ne ex_ne') h.2).1).1

/-- The entry of an expanded family from its tables. -/
theorem eval_tab (hM : 0 < C.M) (hphi : cvz (om C.M) C.phi = 0) (hlo : lo ≤ d) {F : FamDiagram}
    (hF : FitP lo C F) (c : Cn) (n : ℕ) {σ : ℕ → ℕ} (hσ : ∀ i < F.base.bnd.length, σ i < d) :
    (F.famExpand n).eval (env C d gs) σ =
      fo F.links.length F.base.bnd.length d
        (fun a x => tv (om C.M) (vals d gs) (tabs C F c).O (a ++ x))
        ((fm F.links.length d (vt F.links.length d (om C.M) (vals d gs) (tabs C F c).T) ^ n)
          (vt F.links.length d (om C.M) (vals d gs) [(cst 1, diag F.links.length)]))
        ((List.range F.base.bnd.length).map σ) := by
  have ok := hF.ok
  simp only [okF, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have hd : (env C d gs).dimv 0 = d := rfl
  have hwd : ∀ s, wd F (env C d gs) s = List.replicate (wiresOf F s).length d := fun s =>
    map_rep fun w hw => by
      rw [of_decide_eq_true (List.all_eq_true.1 h3 w (mem_wiresOf.1 hw).1), hd]
  have hcd : cd F (env C d gs) = List.replicate F.links.length d :=
    map_rep fun l hl => by rw [of_decide_eq_true (List.all_eq_true.1 h4 l hl), hd]
  have hb : ∀ i < F.base.bnd.length, F.base.boxed (F.base.bnd.getD i Port.dflt).node = false := by
    intro i hi
    have := List.all_eq_true.1 h5 _ (List.getElem_mem hi)
    rw [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [List.getD_eq_getElem _ _ hi]
    exact this.2
  have xlen : ((List.range F.base.bnd.length).map σ).length = F.base.bnd.length := by simp
  have xat : ∀ i < F.base.bnd.length, ((List.range F.base.bnd.length).map σ).getD i 0 = σ i := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have xmem : (List.range F.base.bnd.length).map σ ∈ Cs F.base.bnd.length d :=
    mem_vecs' _ _ (by simp) fun i hi => by
      rw [List.length_replicate] at hi
      rw [xat i hi]
      simpa [List.getD_eq_getElem?_getD, hi] using hσ i hi
  have pos : ∀ i < F.base.bnd.length, posn F n i 0 = i := by
    intro i hi
    rw [posn, hF.slots, List.findIdx_eq (by simpa using hi)]
    refine ⟨by simp, fun j hj => ?_⟩
    have : ¬ j = i := by omega
    simp [this]
  have slot : ∀ i < F.base.bnd.length, (slotV F n σ false 0).getD i 0 =
      ((List.range F.base.bnd.length).map σ).getD i 0 := by
    intro i hi
    rw [xat i hi, slotV]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    have := hb i hi
    rw [List.getD_eq_getElem?_getD] at this
    rw [ite_eq_left this, pos i hi]
  have hstep : ∀ j, ∀ a ∈ Cs F.links.length d, ∀ c' ∈ Cs F.links.length d,
      stepV F (env C d gs) n σ j a c' =
        vt F.links.length d (om C.M) (vals d gs) (tabs C F c).T a c' := by
    intro j a ha c' hc
    obtain ⟨l1, l2⟩ := app_low ha hc
    have := part_tab (gs := gs) hM hphi hlo hF.ph h1 n j (v := []) (s := slotV F n σ true j)
      (vecs_rep ha).1 (vecs_rep hc).1 rfl (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun i hi => by rw [List.append_nil]; exact l2 i (by omega))
    rw [List.append_nil] at this
    rw [stepV, hwd, vt, cutf, ite_eq_left ⟨ha, hc⟩]
    exact this
  rw [entry hF.plain, hcd]
  rw [fo_apply, ite_eq_left xmem]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  refine congrArg List.sum (List.map_congr_left fun b hb' => ?_)
  rw [pow_prodL hstep n ha hb']
  congr 1
  obtain ⟨l1, l2⟩ := app_low ha hb'
  obtain ⟨k1, k2⟩ := app_low (j := F.links.length + F.links.length) (a := a ++ b)
    (mem_vecs' _ _ (by simp [l1]) fun i hi => by
      rw [List.length_replicate] at hi
      simpa [List.getD_eq_getElem?_getD, hi] using l2 i hi) xmem
  have := part_tab (gs := gs) hM hphi hlo hF.ph h2 n 0 (s := slotV F n σ false 0)
    (vecs_rep ha).1 (vecs_rep hb').1 xlen slot (fun i hi => k2 i (by omega))
  rw [outV, hwd]
  exact this

/-- Two families whose nodes treat all labels alike but those below `lo` are equal at every
dimension `d ≥ lo` and every count when their tables pass `agreeT`. -/
theorem open_pattern {C : Cal} (gs : List ℝ) {f g : List ℤ} {ps : List ℕ}
    (hC : phiOK C.M C.phi f g ps = true) {FL FR : FamDiagram} (hlo : 0 < lo) (hl : FitP lo C FL)
    (hr : FitP lo C FR) (hn : FL.base.bnd.length = FR.base.bnd.length) {cl cr : Cn}
    {bl br : List Pat}
    (h : agreeT C.phi lo FL.base.bnd.length (tabs C FL cl) (tabs C FR cr) bl br = true)
    (d : ℕ) (hd : lo ≤ d) (n : ℕ) :
    DEqual (env C d gs) (sca C d gs cl n) (FL.famExpand (cl.a * n + cl.b))
      (sca C d gs cr n) (FR.famExpand (cr.a * n + cr.b)) := by
  obtain ⟨hM, hphi⟩ := phi_zero hC
  have : NeZero d := ⟨by omega⟩
  have dims : ∀ {F : FamDiagram}, FitP lo C F → ∀ k,
      (F.famExpand k).bdims = List.replicate F.base.bnd.length 0 := by
    intro F hF k
    have ok := hF.ok
    simp only [okF, Bool.and_eq_true] at ok
    rw [bdims_eq hF.plain, hF.slots, List.map_map]
    refine (map_rep (c := 0) fun i hi => ?_).trans (by simp)
    have hi' := List.mem_range.1 hi
    have := List.all_eq_true.1 ok.2 _ (List.getElem_mem hi')
    rw [Bool.and_eq_true] at this
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ hi']
    exact of_decide_eq_true this.1
  refine ⟨by rw [dims hl, dims hr, hn], fun σ hσ => ?_⟩
  have hs : ∀ i < FL.base.bnd.length, σ i < d := by
    intro i hi
    have hlen : (FL.famExpand (cl.a * n + cl.b)).bnd.length = FL.base.bnd.length := by
      have := congrArg List.length (dims hl (cl.a * n + cl.b))
      simpa [Diagram.bdims] using this
    have := hσ i (by rw [hlen]; exact hi)
    rw [dims hl] at this
    have e : (List.replicate FL.base.bnd.length 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rwa [e] at this
  have okl := hl.ok
  have okr := hr.ok
  simp only [okF, Bool.and_eq_true] at okl okr
  have tl := partT_inv hphi hd okl.1.1.1.1
  have tr := partT_inv hphi hd okr.1.1.1.1
  have ol := partT_inv hphi hd okl.1.1.1.2
  have or : TInv lo (2 * FR.links.length + FL.base.bnd.length) (tabs C FR cr).O := by
    rw [hn]; exact partT_inv hphi hd okr.1.1.1.2
  rw [Nat.add_zero, two_mul] at tl tr
  rw [eval_tab hM hphi hd hl cl _ hs, eval_tab hM hphi hd hr cr _ (by rw [← hn]; exact hs), ← hn]
  exact agree_all (l := tabs C FL cl) (r := tabs C FR cr) hphi (xs_ne ex_ne') hd ev_dE tl tr ol or h n
    (mem_vecs' _ _ (by simp) fun i hi => by
      rw [List.length_replicate] at hi
      simpa [List.getD_eq_getElem?_getD, hi] using hs i hi)

end family

end PW

end ArchytasZX
