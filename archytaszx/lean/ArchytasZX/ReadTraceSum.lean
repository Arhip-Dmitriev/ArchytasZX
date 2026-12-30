/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadTraceFam

/-!
# The value of a doubled chain

`famEntry_doubled`: a template with links that is another one doubled has, at every number of copies,
the entry of that one times its conjugate, summed over the discarded ends.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable {C D : Diagram} {L M : List FLink} {b b' : DBox} {n : ℕ}

/-- The slot values `s` below slot `k`, the values `e` of the ends `env` from there on; `ch` gives the
boxes that copy a port. -/
def tjoin (ks : ℕ → ℕ) (ch : Port → List ℕ) (env : List Port) (k : ℕ) (s : ℕ → List ℕ → ℕ)
    {β : (Σ j : Fin env.length, Copies ks (ch env[j])) → ℕ}
    (e : (q : Σ j : Fin env.length, Copies ks (ch env[j])) → Fin (β q)) (i : ℕ) (t : List ℕ) : ℕ :=
  if i < k then s i t else
    if h : ∃ hj : i - k < env.length, t ∈ cidx ks (ch env[i - k]) then e ⟨⟨i - k, h.1⟩, ⟨t, h.2⟩⟩ else 0

/-- The sum over the ends `env` behind slot `k` of `F` times its conjugate; `ch` gives the boxes that copy a
port and `dm` its dimension. -/
noncomputable def trOver (ks : ℕ → ℕ) (ch : Port → List ℕ) (dm : Port → ℕ) (env : List Port) (k : ℕ)
    (F : (ℕ → List ℕ → ℕ) → ℂ) (s s' : ℕ → List ℕ → ℕ) : ℂ :=
  ∑ e : (q : Σ j : Fin env.length, Copies ks (ch env[j])) → Fin (dm env[q.1]),
    F (tjoin ks ch env k s e) * (starRingEnd ℂ) (F (tjoin ks ch env k s' e))

theorem famTraced_over (C : Diagram) (L : List FLink) (n : ℕ) (E : Env) (env : List Port) (k : ℕ)
    (s s' : ℕ → List ℕ → ℕ) : C.famTraced L n E env k s s' =
      trOver (fun _ => n) C.legChain (fun p => E.dimv (C.portDim p)) env k (C.famEntry L n E) s s' := rfl

theorem traced_over (A : Diagram) (E : Env) (ks : ℕ → ℕ) (env : List Port) (k : ℕ) (s s' : ℕ → List ℕ → ℕ) :
    A.traced E ks env k s s' =
      trOver ks A.legChain (fun p => E.dimv (A.portDim p)) env k (A.openEntry E ks) s s' := rfl

/-- The ends of the links in a row. -/
def ends4 (L : List FLink) : List Port := L.flatMap FLink.legs

/-- `D` with the links `M` is `C` with the links `L` doubled, both with their links open and these before
the traced ends: `i` and `j` are the inputs in this order. -/
structure FamDoubled (C D : Diagram) (L M : List FLink) (b b' : DBox) (a k : ℕ) (env : List Port)
    (Os Fs Gs : List DNode) (c : ℕ → ℕ → ℕ) (cp : DNode → ℕ) (i j : List Port) : Prop where
  shut : Shut C L b
  shut' : Shut D M b'
  dbl : Doubled { C.opn L with ins := i } { D.opn M with ins := j } a (k + (ends4 L).length) env Os Fs Gs c cp
  pi : i.Perm (C.opn L).ins
  pj : j.Perm (D.opn M).ins
  lnk : M.Perm (L.map (moveL (twin c Fs Gs 0)) ++ L.map (moveL (twin c Fs Gs 1)))
  one : M.Nodup
  ak : a ≤ k
  klen : k ≤ C.bnd.length
  blen : D.bnd.length = 2 * k
  bnd : ({ C.opn L with ins := i } : Diagram).bnd = C.bnd.take k ++ (ends4 L ++ env)
  back : C.bnd.drop k = env
  bnd' : ({ D.opn M with ins := j } : Diagram).bnd = D.bnd.take (a + k) ++
    ((ends4 L).map (twin c Fs Gs 0) ++ (D.bnd.drop (a + k) ++ (ends4 L).map (twin c Fs Gs 1)))
  slot : ∀ r ∈ [0, 1], ∀ x < k, D.bnd[slotOf a k r x]? = some (twin c Fs Gs r (C.bnd.getD x Port.dflt))
  same : ∀ l ∈ L, ∀ q ∈ l.legs, C.portDim q = C.portDim l.l1

/-- The value at a leg of a link is that of a piece, and the same piece of the moved link has the value
at the moved leg. -/
theorem Shut.leg_piece (u : Shut C L b) {l : FLink} (hl : l ∈ L) {q : Port} (hq : q ∈ l.legs) {t : List ℕ}
    (ht : t ∈ cidx (fun _ => n) (C.legChain q)) : ∃ t' ≤ n, ∀ (f : Port → Port) (M : List FLink)
      (X : FWire → ℕ), (ends4 M).Nodup → moveL f l ∈ M →
        legVal n M X (.at (f q) (t.headD 0) 0) = X (.link (moveL f l) t') := by
  have hb : q ∈ (C.opn L).bnd := by
    rw [opn_bnd]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hq⟩)
  rw [u.chain q hb] at ht
  obtain ⟨h1, -⟩ := mem_one ht
  obtain ⟨b1, b2, b3, b4⟩ := u.ends l hl
  simp only [FLink.legs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [b1] at h1
    have h1 : t.headD 0 < n := by simpa [cps] using h1
    exact ⟨_, h1, fun f M X hM hm => (legVal_port hM X hm).1 _ h1⟩
  · rw [b2] at h1
    have h1 : t.headD 0 < n := by simpa [cps] using h1
    exact ⟨_, h1.le, fun f M X hM hm => (legVal_port hM X hm).2.1 _ h1⟩
  · rw [b3] at h1
    have h1 : t.headD 0 = 0 := by simpa [cps] using h1
    rw [h1]
    exact ⟨_, le_rfl, fun f M X hM hm => (legVal_port hM X hm).2.2.1⟩
  · rw [b4] at h1
    have h1 : t.headD 0 = 0 := by simpa [cps] using h1
    rw [h1]
    exact ⟨_, Nat.zero_le _, fun f M X hM hm => (legVal_port hM X hm).2.2.2⟩

/-- The value `s` below slot `k`, the pieces `x` at the link ends behind it. -/
def before (L : List FLink) (n k : ℕ) (s : ℕ → List ℕ → ℕ) (x : FWire → ℕ) (i : ℕ) (t : List ℕ) : ℕ :=
  if i < k then s i t else legVal n L x (.at ((ends4 L).getD (i - k) Port.dflt) (t.headD 0) 0)

theorem legVal_congr {x y : FWire → ℕ} (h : ∀ k ∈ FamDiagram.pieces n L, x k = y k) (s : FLeg) :
    legVal n L x s = legVal n L y s := by
  unfold legVal
  split
  · next k hk => exact h _ (List.mem_of_find?_eq_some hk)
  · rfl

theorem before_congr {x y : FWire → ℕ} (h : ∀ k ∈ FamDiagram.pieces n L, x k = y k) (k : ℕ)
    (s : ℕ → List ℕ → ℕ) : before L n k s x = before L n k s y := by
  funext i t
  unfold before
  split
  · rfl
  · exact legVal_congr h _

/-- The dimension of the pieces of a link. -/
def lenv (C : Diagram) (E : Env) : FWire → ℕ
  | .link l _ => E.dimv (C.portDim l.l1)
  | _ => 0

section
variable {ks : ℕ → ℕ} {ch : Port → List ℕ} {env : List Port} {k : ℕ} {s : ℕ → List ℕ → ℕ}
  {β : (Σ j : Fin env.length, Copies ks (ch env[j])) → ℕ}

theorem join_below (e : (q : Σ j : Fin env.length, Copies ks (ch env[j])) → Fin (β q)) {i : ℕ} (hi : i < k)
    (t : List ℕ) : tjoin ks ch env k s e i t = s i t := by
  unfold tjoin; rw [if_pos hi]

theorem join_back (e : (q : Σ j : Fin env.length, Copies ks (ch env[j])) → Fin (β q)) {i m : ℕ} (hi : i = k + m)
    (t : List ℕ) : tjoin ks ch env k s e i t =
      if h : ∃ hj : m < env.length, t ∈ cidx ks (ch env[m]) then (e ⟨⟨m, h.1⟩, ⟨t, h.2⟩⟩ : ℕ) else 0 := by
  have aux : ∀ q, q = m →
      (if h : ∃ hj : q < env.length, t ∈ cidx ks (ch env[q]) then (e ⟨⟨q, h.1⟩, ⟨t, h.2⟩⟩ : ℕ) else 0) =
        if h : ∃ hj : m < env.length, t ∈ cidx ks (ch env[m]) then (e ⟨⟨m, h.1⟩, ⟨t, h.2⟩⟩ : ℕ) else 0 := by
    rintro _ rfl; rfl
  unfold tjoin
  rw [if_neg (by omega)]
  exact aux _ (by omega)

end

theorem getElem?_nodup {l : List Port} (h : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (e : l[j]? = some l[i]) : j = i := by
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at e
  exact (List.Nodup.getElem_inj_iff h).1 e

variable {a k : ℕ} {env : List Port} {Os Fs Gs : List DNode} {c : ℕ → ℕ → ℕ} {cp : DNode → ℕ}
  {i j : List Port} {E : Env}

section
variable (H : FamDoubled C D L M b b' a k env Os Fs Gs c cp i j)
include H

theorem FamDoubled.wfA : WF ({ C.opn L with ins := i } : Diagram) :=
  WF_perm_bnd (C.opn L) _ i (List.Perm.refl _) H.pi H.shut.wf

theorem FamDoubled.wfD : WF ({ D.opn M with ins := j } : Diagram) :=
  WF_perm_bnd (D.opn M) _ j (List.Perm.refl _) H.pj H.shut'.wf

omit H in
theorem opened_chain (C : Diagram) (L : List FLink) (i : List Port) :
    ({ C.opn L with ins := i } : Diagram).legChain = C.legChain :=
  funext fun p => legChain_congr (D := C) (D' := { C.opn L with ins := i }) rfl rfl p

theorem FamDoubled.dimL {l : FLink} (hl : l ∈ L) {q : Port} (hq : q ∈ l.legs) (t : ℕ) :
    E.dimv (C.portDim q) = lenv C E (.link l t) := by rw [H.same l hl q hq]; rfl

/-- The slots of the opened template in the order of its ports. -/
theorem FamDoubled.slotA (p : ℕ) (hp : p < ({ C.opn L with ins := i } : Diagram).bnd.length) :
    (p < k ∧ ∃ h : p < C.bnd.length, ({ C.opn L with ins := i } : Diagram).bnd[p] = C.bnd[p]) ∨
    (∃ m, ∃ h : m < (ends4 L).length, p = k + m ∧ ({ C.opn L with ins := i } : Diagram).bnd[p] = (ends4 L)[m]) ∨
    ∃ m, ∃ h : m < env.length, p = k + (ends4 L).length + m ∧ ∃ h' : k + m < C.bnd.length,
      ({ C.opn L with ins := i } : Diagram).bnd[p] = C.bnd[k + m] ∧ C.bnd[k + m] = env[m] := by
  have hk := H.klen
  have ht : (C.bnd.take k).length = k := by simp [hk]
  simp only [H.bnd] at hp ⊢
  rw [List.length_append, List.length_append, ht] at hp
  by_cases h1 : p < k
  · exact .inl ⟨h1, by omega, by rw [List.getElem_append_left (by omega), List.getElem_take]⟩
  by_cases h2 : p < k + (ends4 L).length
  · refine .inr (.inl ⟨p - k, by omega, by omega, ?_⟩)
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp only [ht]
  · have he : env.length = C.bnd.length - k := by rw [← H.back, List.length_drop]
    have hm : ∀ (m : ℕ) (hm : m < env.length), C.bnd[k + m]'(by omega) = env[m] := fun m hm => by
      simp only [← H.back, List.getElem_drop]
    refine .inr (.inr ⟨p - k - (ends4 L).length, by omega, by omega, by omega, ?_, hm _ _⟩)
    rw [hm _ (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [ht]

theorem FamDoubled.legVal_lt {q : Port} (hq : q ∈ ends4 L) {t : List ℕ}
    (ht : t ∈ cidx (fun _ => n) (C.legChain q))
    (x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (lenv C E k)) :
    legVal n L (FamDiagram.onPieces n x) (.at q (t.headD 0) 0) < E.dimv (C.portDim q) := by
  obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨t', ht', h⟩ := H.shut.leg_piece hl hq ht
  have := h id L (FamDiagram.onPieces n x) (List.nodup_append.1 H.shut.nodup).2.1 hl
  rw [H.dimL hl hq t']
  have hm : FWire.link l t' ∈ FamDiagram.pieces n L := mem_pieces.2 ⟨l, hl, t', ht', rfl⟩
  refine lt_of_eq_of_lt this ?_
  show FamDiagram.onPieces n x (.link l t') < _
  simp only [FamDiagram.onPieces, hm, dite_true]
  exact (x ⟨_, hm⟩).2

/-- The entry of the copies with `e` on the discards is the sum over the pieces of the entries of the
opened diagram. -/
theorem FamDoubled.entry_sum (hE : E.mult = fun _ => n) {s : ℕ → List ℕ → ℕ}
    (hs : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      s i t < E.dimv (C.portDim C.bnd[i]))
    (e : (q : Σ j : Fin env.length, Copies (fun _ => n) (C.legChain env[j])) → Fin (E.dimv (C.portDim env[q.1]))) :
    C.famEntry L n E (tjoin (fun _ => n) C.legChain env k s e) =
      ∑ x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (lenv C E k),
        ({ C.opn L with ins := i } : Diagram).openEntry E (fun _ => n)
          (tjoin (fun _ => n) C.legChain env (k + (ends4 L).length)
            (before L n k s (FamDiagram.onPieces n x)) e) := by
  have hkl := H.klen
  have he : env.length = C.bnd.length - k := by rw [← H.back, List.length_drop]
  have hnd := (ends_nodup H.shut.wf).2
  have hbk : ∀ (m : ℕ) (hm : m < env.length), C.bnd[k + m]'(by omega) = env[m] := fun m hm => by
    simp only [← H.back, List.getElem_drop]
  rw [H.shut.famEntry_eq (fun l hl q hq t => H.dimL hl hq t) hE _ ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hent := entry_evalD (E := E) H.wfA
      (tjoin (fun _ => n) C.legChain env (k + (ends4 L).length)
            (before L n k s (FamDiagram.onPieces n x)) e) ?_
    · rw [hE] at hent ⊢
      rw [hent]
      refine (evalD_ports H.shut.wf H.pi E _ fun p hp y hy t ht => ?_).symm
      have hyl : y < ({ C.opn L with ins := i } : Diagram).bnd.length := (List.getElem?_eq_some_iff.1 hy).1
      rw [List.getElem?_eq_getElem hyl, Option.some.injEq] at hy
      have hobl : (C.opn L).bnd.length = C.bnd.length + (ends4 L).length := by
        rw [opn_bnd, List.length_append]; rfl
      have hidx : ∀ (z : ℕ) (hz : z < C.bnd.length), (C.opn L).bnd[p] = C.bnd[z] → z = p := fun z hz h => by
        refine getElem?_nodup hnd hp (by omega) ?_
        rw [h, opn_bnd, List.getElem?_append_left hz, List.getElem?_eq_getElem hz]
      rcases H.slotA y hyl with ⟨h1, h2, h3⟩ | ⟨m, h1, h2, h3⟩ | ⟨m, h1, h2, h4, h3, -⟩
      · obtain rfl := hidx y h2 (hy ▸ h3)
        rw [join_below _ (by omega)]
        unfold before openAt
        rw [if_pos h1, if_pos h2, join_below _ h1]
      · have hmp : C.bnd.length + m = p := by
          refine getElem?_nodup hnd hp (by omega) ?_
          rw [← hy, h3, opn_bnd, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact List.getElem?_eq_getElem h1
        rw [join_below _ (by omega)]
        unfold before openAt
        rw [if_neg (by omega), if_neg (by omega), List.getD_eq_getElem _ _ hp, ← hy, h3, h2,
          Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h1]
      · obtain rfl := hidx (k + m) h4 (hy ▸ h3)
        rw [join_back _ h2]
        unfold openAt
        rw [if_pos h4, join_back _ rfl]
    · intro p hp t ht
      rw [hE, opened_chain] at ht
      rcases H.slotA p hp with ⟨h1, h2, h3⟩ | ⟨m, h1, h2, h3⟩ | ⟨m, h1, h2, h4, h3, h5⟩
      · rw [join_below _ (by omega)]
        unfold before
        rw [if_pos h1, h3]
        rw [h3] at ht
        exact hs p h2 h1 t ht
      · rw [join_below _ (by omega)]
        unfold before
        rw [if_neg (by omega), show p - k = m by omega, List.getD_eq_getElem _ _ h1, h3]
        rw [h3] at ht
        exact H.legVal_lt (List.getElem_mem h1) ht x
      · rw [join_back _ h2]
        rw [h3, h5] at ht ⊢
        rw [dif_pos ⟨h1, ht⟩]
        exact (e ⟨⟨m, h1⟩, ⟨t, ht⟩⟩).2
  · intro p hp t ht
    rw [hE] at ht
    by_cases h : p < k
    · rw [join_below _ h]; exact hs p hp h t ht
    · have h1 : p - k < env.length := by omega
      have h2 : C.bnd[p] = env[p - k] := by rw [← hbk _ h1]; congr 1; omega
      rw [join_back _ (show p = k + (p - k) by omega)]
      rw [h2] at ht ⊢
      rw [dif_pos ⟨h1, ht⟩]
      exact (e ⟨⟨p - k, h1⟩, ⟨t, ht⟩⟩).2

/-- The moved leg of the doubled diagram: chain and dimension. -/
theorem FamDoubled.moved {p : Port} (hp : p ∈ (C.opn L).bnd) (hv : p ∉ env) {r : ℕ} (hr : r ∈ [0, 1]) :
    D.legChain (twin c Fs Gs r p) = C.legChain p ∧ D.portDim (twin c Fs Gs r p) = C.portDim p := by
  have h := (H.dbl.legs p (bnd_legs H.shut.wf hp) hv r hr).2
  rw [opened_chain, opened_chain] at h
  exact h

theorem FamDoubled.kept {x : ℕ} (hx : x < k) (hx' : x < C.bnd.length) :
    C.bnd[x] ∈ (C.opn L).bnd ∧ C.bnd[x] ∉ env := by
  have hm : C.bnd[x] ∈ C.bnd := List.getElem_mem hx'
  refine ⟨opn_bnd (C := C) (L := L) ▸ List.mem_append_left _ hm, fun h => ?_⟩
  have hn := (List.nodup_append.1 H.shut.nodup).1
  rw [← List.take_append_drop k C.bnd, H.back] at hn
  exact (List.nodup_append.1 hn).2.2 _ (List.mem_take_iff_getElem.2 ⟨x, by omega, rfl⟩) _ h rfl

theorem FamDoubled.link_kept {q : Port} (hq : q ∈ ends4 L) : q ∈ (C.opn L).bnd ∧ q ∉ env := by
  refine ⟨opn_bnd (C := C) (L := L) ▸ List.mem_append_right _ hq, fun h => ?_⟩
  exact (List.nodup_append.1 H.shut.nodup).2.2 q (List.mem_of_mem_drop (H.back ▸ h)) q hq rfl

/-- The slots of the doubled template. -/
theorem FamDoubled.slotD (p : ℕ) (hp : p < D.bnd.length) : ∃ r ∈ [0, 1], ∃ x, ∃ hx : x < C.bnd.length,
    x < k ∧ p = slotOf a k r x ∧ D.bnd[p] = twin c Fs Gs r C.bnd[x] := by
  have h1 := H.blen
  have h2 := H.ak
  have h3 := H.klen
  have key : ∀ r ∈ [0, 1], ∀ x < k, p = slotOf a k r x → ∃ r ∈ [0, 1], ∃ x, ∃ hx : x < C.bnd.length,
      x < k ∧ p = slotOf a k r x ∧ D.bnd[p] = twin c Fs Gs r C.bnd[x] := fun r hr x hx e => by
    refine ⟨r, hr, x, by omega, hx, e, ?_⟩
    have := H.slot r hr x hx
    rw [← e, List.getElem?_eq_getElem hp, Option.some.injEq, List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  by_cases c1 : p < a
  · exact key 0 (by simp) p (by omega) (by simp [slotOf, c1])
  by_cases c2 : p < 2 * a
  · exact key 1 (by simp) (p - a) (by omega) (by unfold slotOf; rw [if_pos (by omega)]; omega)
  by_cases c3 : p < a + k
  · exact key 0 (by simp) (p - a) (by omega) (by unfold slotOf; rw [if_neg (by omega)]; omega)
  · exact key 1 (by simp) (p - k) (by omega) (by unfold slotOf; rw [if_neg (by omega)]; omega)

/-- The value at a moved link end is that of the moved pieces. -/
theorem FamDoubled.legVal_moved {r : ℕ} (hr : r ∈ [0, 1]) {q : Port} (hq : q ∈ ends4 L) {t : List ℕ}
    (ht : t ∈ cidx (fun _ => n) (C.legChain q)) (X : FWire → ℕ) :
    legVal n L (fun k => X (moveW (twin c Fs Gs r) k)) (.at q (t.headD 0) 0) =
      legVal n M X (.at (twin c Fs Gs r q) (t.headD 0) 0) := by
  obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨t', -, h⟩ := H.shut.leg_piece hl hq ht
  have h1 := h id L (fun k => X (moveW (twin c Fs Gs r) k)) (List.nodup_append.1 H.shut.nodup).2.1 hl
  refine Eq.trans h1 (h (twin c Fs Gs r) M X (List.nodup_append.1 H.shut'.nodup).2.1 ?_).symm
  refine H.lnk.mem_iff.2 (List.mem_append.2 ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl (List.mem_map_of_mem hl)
  · exact .inr (List.mem_map_of_mem hl)

theorem FamDoubled.mem_moved {r : ℕ} (hr : r ∈ [0, 1]) {q : Port} (hq : q ∈ ends4 L) :
    twin c Fs Gs r q ∈ ends4 M := by
  obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
  refine List.mem_flatMap.2 ⟨moveL (twin c Fs Gs r) l, H.lnk.mem_iff.2 (List.mem_append.2 ?_), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (List.mem_map_of_mem hl)
    · exact .inr (List.mem_map_of_mem hl)
  · simp only [FLink.legs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [moveL, FLink.legs]

/-- The doubled diagram at the pieces `X` is read at the slot values of the two sides. -/
theorem FamDoubled.eval_side (s s' : ℕ → List ℕ → ℕ) (X : FWire → ℕ) :
    (D.opn M).evalD E (fun _ => n) (openAt D M n (beside a k s s') X) =
      ({ D.opn M with ins := j } : Diagram).evalD E (fun _ => n)
        (beside a (k + (ends4 L).length)
          (before L n k s fun k => X (moveW (twin c Fs Gs 0) k))
          (before L n k s' fun k => X (moveW (twin c Fs Gs 1) k))) := by
  have h1 := H.blen
  have h2 := H.ak
  have hnd := (ends_nodup H.shut'.wf).2
  refine (evalD_ports H.shut'.wf H.pj E _ fun p hp y hy t ht => ?_).symm
  rw [opn_chain] at ht
  have hobl : (D.opn M).bnd.length = D.bnd.length + (ends4 M).length := by
    rw [opn_bnd, List.length_append]; rfl
  have htl : (D.bnd.take (a + k)).length = a + k := by rw [List.length_take]; omega
  have hidx : ∀ (z : ℕ), D.bnd[z]? = some (D.opn M).bnd[p] → z = p := fun z h => by
    have hz : z < D.bnd.length := (List.getElem?_eq_some_iff.1 h).1
    exact getElem?_nodup hnd hp (by omega) (by rw [← h, opn_bnd, List.getElem?_append_left hz])
  have hlink : ∀ r ∈ [0, 1], ∀ (m : ℕ) (hm : m < (ends4 L).length),
      (D.opn M).bnd[p] = twin c Fs Gs r (ends4 L)[m] →
      legVal n L (fun k => X (moveW (twin c Fs Gs r) k)) (.at ((ends4 L).getD m Port.dflt) (t.headD 0) 0) =
        openAt D M n (beside a k s s') X p t := fun r hr m hm e => by
    have hq : (ends4 L)[m] ∈ ends4 L := List.getElem_mem hm
    obtain ⟨k1, k2⟩ := H.link_kept hq
    rw [List.getD_eq_getElem _ _ hm]
    have ht' : t ∈ cidx (fun _ => n) (C.legChain (ends4 L)[m]) := by
      rw [← (H.moved k1 k2 hr).1, ← e]; exact ht
    rw [H.legVal_moved hr hq ht' X]
    unfold openAt
    rw [if_neg, List.getD_eq_getElem _ _ hp, e]
    intro hlt
    have : (D.opn M).bnd[p] = D.bnd[p] := by
      simp only [opn_bnd]; exact List.getElem_append_left hlt
    exact (List.nodup_append.1 H.shut'.nodup).2.2 _ (List.getElem_mem hlt) _
      (this ▸ e ▸ H.mem_moved hr hq) rfl
  have hopen : ∀ z, D.bnd[z]? = some (D.opn M).bnd[p] →
      openAt D M n (beside a k s s') X p t = beside a k s s' z t := fun z h => by
    have hz : z < D.bnd.length := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl := hidx z h
    unfold openAt; rw [if_pos hz]
  rw [H.bnd'] at hy
  by_cases c1 : y < a + k
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt c1] at hy
    rw [hopen y hy]
    unfold beside before
    by_cases d1 : y < a
    · rw [if_pos d1, if_pos d1, if_pos (by omega)]
    · rw [if_neg d1, if_neg d1]
      by_cases d2 : y < 2 * a
      · rw [if_pos d2, if_pos d2, if_pos (by omega)]
      · rw [if_neg d2, if_neg d2, if_pos (by omega), if_pos c1, if_pos (by omega)]
  rw [List.getElem?_append_right (by omega), htl] at hy
  by_cases c2 : y < a + k + (ends4 L).length
  · rw [List.getElem?_append_left (by rw [List.length_map]; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at hy
    rw [← hlink 0 (by simp) _ _ hy.symm]
    unfold beside before
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      show y - a - k = y - (a + k) by omega]
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map] at hy
  have hdl : (D.bnd.drop (a + k)).length = k - a := by rw [List.length_drop]; omega
  by_cases c3 : y < a + k + (ends4 L).length + (k - a)
  · rw [List.getElem?_append_left (by omega), List.getElem?_drop] at hy
    rw [hopen _ hy]
    unfold beside before
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  · rw [List.getElem?_append_right (by omega), hdl] at hy
    obtain ⟨hyl, -⟩ := List.getElem?_eq_some_iff.1 hy
    rw [List.length_map] at hyl
    rw [List.getElem?_map, List.getElem?_eq_getElem hyl, Option.map_some, Option.some.injEq] at hy
    rw [← hlink 1 (by simp) _ hyl hy.symm]
    unfold beside before
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show y - (k + (ends4 L).length) - k = y - (a + k) - (ends4 L).length - (k - a) by omega]

/-- The values of the two sides are in range at the slots of the doubled template. -/
theorem FamDoubled.beside_range {s s' : ℕ → List ℕ → ℕ}
    (hs : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      s i t < E.dimv (C.portDim C.bnd[i]))
    (hs' : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      s' i t < E.dimv (C.portDim C.bnd[i])) :
    ∀ p (hp : p < D.bnd.length), ∀ t ∈ cidx (fun _ => n) (D.legChain D.bnd[p]),
      beside a k s s' p t < E.dimv (D.portDim D.bnd[p]) := by
  intro p hp t ht
  obtain ⟨r, hr, x, hx, hxk, e, he⟩ := H.slotD p hp
  obtain ⟨k1, k2⟩ := H.kept hxk hx
  obtain ⟨m1, m2⟩ := H.moved k1 k2 hr
  rw [he, m1] at ht
  rw [he, m2, e]
  obtain ⟨b1, b2⟩ := beside_slot H.ak s s' hxk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [b1]; exact hs x hx hxk t ht
  · rw [b2]; exact hs' x hx hxk t ht

/-- The doubled chain has the value of the discards at every number of copies. -/
theorem famEntry_doubled (hE : E.mult = fun _ => n) (h0 : ∀ j, ex (E.phase 0 j) = 1)
    (hc : ∀ n ∈ Os, ∀ os is, val E id ⟨n.kind, os, is, n.dim, cp n⟩ =
      (starRingEnd ℂ) (val E id ⟨n.kind, os, is, n.dim, n.ph⟩)) {s s' : ℕ → List ℕ → ℕ}
    (hs : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      s i t < E.dimv (C.portDim C.bnd[i]))
    (hs' : ∀ i (hi : i < C.bnd.length), i < k → ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]),
      s' i t < E.dimv (C.portDim C.bnd[i])) :
    D.famEntry M n E (beside a k s s') = C.famTraced L n E env k s s' := by
  have hbs : ∀ {s : ℕ → List ℕ → ℕ}, (∀ i (hi : i < C.bnd.length), i < k →
      ∀ t ∈ cidx (fun _ => n) (C.legChain C.bnd[i]), s i t < E.dimv (C.portDim C.bnd[i])) →
      ∀ (x : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (lenv C E k)) p
        (hp : p < ({ C.opn L with ins := i } : Diagram).bnd.length), p < k + (ends4 L).length →
        ∀ t ∈ cidx (fun _ => n) (C.legChain ({ C.opn L with ins := i } : Diagram).bnd[p]),
          before L n k s (FamDiagram.onPieces n x) p t <
            E.dimv (C.portDim ({ C.opn L with ins := i } : Diagram).bnd[p]) := by
    intro s hs x p hp hpk t ht
    unfold before
    rcases H.slotA p hp with ⟨h1, h2, h3⟩ | ⟨m, h1, h2, h3⟩ | ⟨m, h1, h2, h4, h3, h5⟩
    · rw [if_pos h1, h3]
      rw [h3] at ht
      exact hs p h2 h1 t ht
    · rw [if_neg (by omega), show p - k = m by omega, List.getD_eq_getElem _ _ h1, h3]
      rw [h3] at ht
      exact H.legVal_lt (List.getElem_mem h1) ht x
    · omega
  have hdM : ∀ l ∈ M, ∀ q ∈ [l.l1, l.l2, l.e1, l.e2], ∀ t, E.dimv (D.portDim q) = lenv D E (.link l t) := by
    intro l hl q hq t
    have key : ∀ r ∈ [0, 1], ∀ m ∈ L, l = moveL (twin c Fs Gs r) m →
        E.dimv (D.portDim q) = lenv D E (.link l t) := by
      rintro r hr m hm rfl
      have hd : ∀ p ∈ m.legs, D.portDim (twin c Fs Gs r p) = C.portDim m.l1 := fun p hp => by
        obtain ⟨k1, k2⟩ := H.link_kept (List.mem_flatMap.2 ⟨m, hm, hp⟩)
        rw [(H.moved k1 k2 hr).2, H.same m hm p hp]
      show _ = E.dimv (D.portDim (twin c Fs Gs r m.l1))
      rw [hd m.l1 (by simp [FLink.legs])]
      simp only [moveL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rw [hd _ (by simp [FLink.legs])]
    rcases List.mem_append.1 (H.lnk.mem_iff.1 hl) with h | h <;> obtain ⟨m, hm, e⟩ := List.mem_map.1 h
    · exact key 0 (by simp) m hm e.symm
    · exact key 1 (by simp) m hm e.symm
  have hdL : ∀ r ∈ [0, 1], ∀ l ∈ L, ∀ t, lenv D E (.link (moveL (twin c Fs Gs r) l) t) = lenv C E (.link l t) := by
    intro r hr l hl t
    obtain ⟨k1, k2⟩ := H.link_kept (List.mem_flatMap.2 ⟨l, hl, show l.l1 ∈ l.legs by simp [FLink.legs]⟩)
    show E.dimv (D.portDim (twin c Fs Gs r l.l1)) = _
    rw [(H.moved k1 k2 hr).2]; rfl
  rw [H.shut'.famEntry_eq hdM hE _ ?_]
  · rw [hE]
    let Φ : (FWire → ℕ) → (FWire → ℕ) → ℂ := fun x y =>
      ({ D.opn M with ins := j } : Diagram).evalD E (fun _ => n)
        (beside a (k + (ends4 L).length) (before L n k s x) (before L n k s' y))
    rw [Finset.sum_congr rfl fun X _ => H.eval_side (E := E) s s' (FamDiagram.onPieces n X)]
    refine (sum_two H.lnk (H.lnk.nodup_iff.1 H.one) (d := lenv C E) (hdL 0 (by simp)) (hdL 1 (by simp)) Φ
      fun x x' y y' hx hy => by simp only [Φ, before_congr hx, before_congr hy]).trans ?_
    have hT : ∀ x y : (k : {k // k ∈ FamDiagram.pieces n L}) → Fin (lenv C E k),
        Φ (FamDiagram.onPieces n x) (FamDiagram.onPieces n y) =
          ({ C.opn L with ins := i } : Diagram).traced E (fun _ => n) env (k + (ends4 L).length)
            (before L n k s (FamDiagram.onPieces n x)) (before L n k s' (FamDiagram.onPieces n y)) := fun x y => by
      have := evalD_doubled H.dbl H.wfA H.wfD E (before L n k s (FamDiagram.onPieces n x))
        (before L n k s' (FamDiagram.onPieces n y)) h0 hc
        (fun p hp hpk t ht => hbs hs x p hp hpk t (by rw [hE, opened_chain] at ht; exact ht))
        fun p hp hpk t ht => hbs hs' y p hp hpk t (by rw [hE, opened_chain] at ht; exact ht)
      rw [hE] at this
      exact this
    simp only [hT]
    simp only [traced_over, famTraced_over, opened_chain]
    unfold trOver
    simp only [H.entry_sum hE hs, H.entry_sum hE hs', map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    rfl
  · intro p hp t ht
    rw [hE] at ht
    exact H.beside_range hs hs' p hp t ht

end

end Diagram

end ArchytasZX
