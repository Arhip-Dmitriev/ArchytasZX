/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.IdxCount

/-!
# The GHZ state on `2 ^ n` wires from a tree of depth `n`

`L`: the Fourier gate on one wire and a binary tree of copies, each adding its wire to a new one. `R`:
one Z spider with `2 ^ n` legs. `famGhz`: for every dimension `d > 0` and every `n` the two expansions
are the same tensor, each with the scalar `1 / sqrt d`.
-/

namespace ArchytasZX

namespace FamGhz

open IDiagram

/-- The circuit. -/
def L : IDiagram :=
  { nodes :=
      [⟨"X0", fun _ => one, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => []⟩,
       ⟨"F1", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"X2", fun n => treeTo 2 n, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => []⟩,
       ⟨"Z3", fun n => treeTo 2 n, .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1, 1],
        fun _ _ => [1]⟩,
       ⟨"X4", fun n => treeTo 2 n, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1],
        fun _ _ => [1, 1]⟩],
    wires :=
      [⟨"X0.out0 - F1.in0", fun _ => one, fun _ c => ⟨0, c, true, 0⟩, fun _ c => ⟨1, c, false, 0⟩⟩,
       ⟨"F1.out0 - Z3.in0", fun n => ifSome n, fun _ _ => ⟨1, [], true, 0⟩,
        fun _ _ => ⟨3, [0, 0], false, 0⟩⟩,
       ⟨"X2.out0 - X4.in0", fun n => treeTo 2 n, fun _ c => ⟨2, c, true, 0⟩,
        fun _ c => ⟨4, c, false, 0⟩⟩,
       ⟨"Z3.out1 - X4.in1", fun n => treeTo 2 n, fun _ c => ⟨3, c, true, 1⟩,
        fun _ c => ⟨4, c, false, 1⟩⟩,
       ⟨"Z3.out0 - child 0 Z3.in0", fun n => treeTo 2 (n - 1), fun _ c => ⟨3, c, true, 0⟩,
        fun _ c => ⟨3, [c.getD 0 0 + 1, 2 * (c.getD 1 0)], false, 0⟩⟩,
       ⟨"X4.out0 - child 1 Z3.in0", fun n => treeTo 2 (n - 1), fun _ c => ⟨4, c, true, 0⟩,
        fun _ c => ⟨3, [c.getD 0 0 + 1, 2 * (c.getD 1 0) + 1], false, 0⟩⟩],
    outs :=
      [⟨"F1.out0", fun n => ifNone n, fun _ _ => ⟨1, [], true, 0⟩⟩,
       ⟨"Z3.out0 X4.out0", fun n => leavesOf 2 n, fun _ c => if c.getD 2 0 = 0 then
        ⟨3, [c.getD 0 0, c.getD 1 0], true, 0⟩ else ⟨4, [c.getD 0 0, c.getD 1 0], true, 0⟩⟩],
    ins := [] }

/-- The spider. -/
def R : IDiagram :=
  { nodes :=
      [⟨"Z0", fun _ => one, .Z, fun _ _ => 1, fun _ _ => 0, fun n _ => List.replicate (2 ^ n) 1,
        fun _ _ => []⟩],
    wires := [],
    outs := [⟨"Z0.out0", fun n => upto (2 ^ n), fun _ c => ⟨0, [], true, c.getD 0 0⟩⟩],
    ins := [] }

/-! ## Every leg has one place -/

theorem mem_tree {l p N : ℕ} : [l, p] ∈ treeTo 2 N ↔ l < N ∧ p < 2 ^ l := by
  rw [mem_treeTo]
  constructor
  · rintro ⟨l', h, p', h', e⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, h'⟩
  · exact fun h => ⟨l, h.1, p, h.2, rfl⟩

theorem m1 : [] ∈ one := mem_one.2 rfl

theorem child {l p i N : ℕ} (hl : l < N - 1) (hp : p < 2 ^ l) (hi : i < 2) :
    [l + 1, 2 * p + i] ∈ treeTo 2 N :=
  mem_tree.2 ⟨by omega, by rw [pow_succ]; omega⟩

/-- The place of a leg of `L`. -/
def locL (n : ℕ) (e : IEnd) : Place :=
  let c := e.copy
  let l := c.getD 0 0
  let p := c.getD 1 0
  match e.node with
  | 0 => .fst 0 []
  | 1 => bif e.out then (if n = 0 then .out 0 [] else .fst 1 []) else .snd 0 []
  | 2 => .fst 2 c
  | 3 => bif e.out then
      (if e.pos = 0 then (if l + 1 = n then .out 1 [l, p, 0] else .fst 4 c) else .fst 3 c)
      else if l = 0 then .snd 1 [] else if p % 2 = 0 then .snd 4 [l - 1, p / 2]
      else .snd 5 [l - 1, p / 2]
  | _ => bif e.out then (if l + 1 = n then .out 1 [l, p, 1] else .fst 5 c)
      else if e.pos = 0 then .snd 2 c else .snd 3 c

theorem goodL (n : ℕ) : L.Good n := by
  refine Good.of_places (locL n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [L, nodup_one, nodup_treeTo]
  · simp [L, nodup_ifNone, nodup_leavesOf]
  · simp [L]
  · simp [L, nodup_one, nodup_treeTo, nodup_ifSome]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq
    · obtain ⟨h, rfl⟩ := mem_ifNone.1 hs
      exact ⟨⟨_, rfl, m1, by simp [INode.side]⟩, by simp [locL, h]⟩
    · obtain ⟨h, p, hp, j, hj, rfl⟩ := mem_leavesOf.1 hs
      have hm : [n - 1, p] ∈ treeTo 2 n := mem_tree.2 ⟨by omega, hp⟩
      have e1 : n - 1 + 1 = n := by omega
      interval_cases j
      · exact ⟨⟨_, rfl, hm, by simp [INode.side]⟩, by simp [locL, e1]⟩
      · exact ⟨⟨_, rfl, hm, by simp [INode.side]⟩, by simp [locL, e1]⟩
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp [L] at hq
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 6 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq
    · rw [mem_one] at hs; subst hs
      exact ⟨⟨⟨_, rfl, m1, by simp [INode.side]⟩, rfl⟩, ⟨⟨_, rfl, m1, by simp [INode.side]⟩, rfl⟩, rfl⟩
    · obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
      exact ⟨⟨⟨_, rfl, m1, by simp [INode.side]⟩, by simp [locL, h]⟩,
        ⟨⟨_, rfl, mem_tree.2 ⟨by omega, by simp⟩, by simp [INode.side]⟩, by simp [locL]⟩, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hs
      exact ⟨⟨⟨_, rfl, hs, by simp [INode.side]⟩, rfl⟩,
        ⟨⟨_, rfl, hs, by simp [INode.side]⟩, by simp [locL]⟩, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hs
      exact ⟨⟨⟨_, rfl, hs, by simp [INode.side]⟩, by simp [locL]⟩,
        ⟨⟨_, rfl, hs, by simp [INode.side]⟩, by simp [locL]⟩, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hs
      have hn : l + 1 ≠ n := by omega
      exact ⟨⟨⟨_, rfl, mem_tree.2 ⟨by omega, hp⟩, by simp [INode.side]⟩, by simp [locL, hn]⟩,
        ⟨⟨_, rfl, child (i := 0) hl hp (by omega), by simp [INode.side]⟩, by simp [locL]⟩, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hs
      have hn : l + 1 ≠ n := by omega
      have h2 : (2 * p + 1) % 2 = 1 := by omega
      have h3 : (2 * p + 1) / 2 = p := by omega
      exact ⟨⟨⟨_, rfl, mem_tree.2 ⟨by omega, hp⟩, by simp [INode.side]⟩, by simp [locL, hn]⟩,
        ⟨⟨_, rfl, child (i := 1) hl hp (by omega), by simp [INode.side]⟩, by simp [locL, h2, h3]⟩, rfl⟩
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 5 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t <;> obtain rfl := Option.some.inj hx
    · rw [mem_one] at hc; subst hc
      cases o <;> simp [INode.side] at hk
      subst hk
      exact ⟨_, rfl, m1, rfl⟩
    · rw [mem_one] at hc; subst hc
      cases o <;> simp [INode.side] at hk <;> subst hk
      · exact ⟨_, rfl, m1, rfl⟩
      · by_cases h : n = 0
        · simp only [locL, cond_true, if_pos h]
          exact ⟨_, rfl, mem_ifNone.2 ⟨h, rfl⟩, rfl⟩
        · simp only [locL, cond_true, if_neg h]
          exact ⟨_, rfl, mem_ifSome.2 ⟨h, rfl⟩, rfl⟩
    · cases o <;> simp [INode.side] at hk
      subst hk
      exact ⟨_, rfl, hc, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hc
      cases o <;> simp [INode.side] at hk
      · subst hk
        by_cases h : l = 0
        · subst h
          obtain rfl : p = 0 := by simpa using hp
          exact ⟨_, rfl, mem_ifSome.2 ⟨by omega, rfl⟩, rfl⟩
        · have hq : p / 2 < 2 ^ (l - 1) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
            rw [Nat.succ_eq_add_one, pow_succ] at hp
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
            omega
          have hm : [l - 1, p / 2] ∈ treeTo 2 (n - 1) := mem_tree.2 ⟨by omega, hq⟩
          by_cases h2 : p % 2 = 0
          · simp only [locL, cond_false, List.getD_cons_zero, List.getD_cons_succ, if_neg h, if_pos h2]
            refine ⟨_, rfl, hm, ?_⟩
            simp only [List.getD_cons_zero, List.getD_cons_succ, IEnd.mk.injEq, List.cons.injEq, and_true,
              true_and]
            omega
          · simp only [locL, cond_false, List.getD_cons_zero, List.getD_cons_succ, if_neg h, if_neg h2]
            refine ⟨_, rfl, hm, ?_⟩
            simp only [List.getD_cons_zero, List.getD_cons_succ, IEnd.mk.injEq, List.cons.injEq, and_true,
              true_and]
            omega
      · by_cases h0 : k = 0
        · subst h0
          by_cases h : l + 1 = n
          · simp only [locL, cond_true, List.getD_cons_zero, List.getD_cons_succ, if_true, if_pos h]
            obtain rfl : l = n - 1 := by omega
            exact ⟨_, rfl, mem_leavesOf.2 ⟨by omega, p, hp, 0, by omega, rfl⟩, rfl⟩
          · simp only [locL, cond_true, List.getD_cons_zero, if_true, if_neg h]
            exact ⟨_, rfl, mem_tree.2 ⟨by omega, hp⟩, rfl⟩
        · obtain rfl : k = 1 := by omega
          exact ⟨_, rfl, hc, rfl⟩
    · obtain ⟨l, hl, p, hp, rfl⟩ := mem_treeTo.1 hc
      cases o <;> simp [INode.side] at hk
      · by_cases h0 : k = 0
        · subst h0; exact ⟨_, rfl, hc, rfl⟩
        · obtain rfl : k = 1 := by omega
          exact ⟨_, rfl, hc, rfl⟩
      · subst hk
        by_cases h : l + 1 = n
        · simp only [locL, cond_true, List.getD_cons_zero, List.getD_cons_succ, if_pos h]
          obtain rfl : l = n - 1 := by omega
          exact ⟨_, rfl, mem_leavesOf.2 ⟨by omega, p, hp, 1, by omega, rfl⟩, rfl⟩
        · simp only [locL, cond_true, List.getD_cons_zero, if_neg h]
          exact ⟨_, rfl, mem_tree.2 ⟨by omega, hp⟩, rfl⟩
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 5 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> first | trivial | exact ⟨rfl, rfl⟩

theorem goodR (n : ℕ) : R.Good n := by
  refine Good.of_places (fun e => .out 0 [e.pos]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [R, nodup_one]
  · simp [R, nodup_upto]
  · simp [R]
  · simp [R]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 1 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i
    obtain rfl := Option.some.inj hq
    obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
    exact ⟨⟨_, rfl, m1, by simpa [INode.side] using hj⟩, rfl⟩
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp [R] at hq
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp [R] at hq
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 1 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t
    obtain rfl := Option.some.inj hx
    rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    exact ⟨_, rfl, mem_upto.2 ⟨k, hk, rfl⟩, rfl⟩
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 1 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t
    obtain rfl := Option.some.inj hx
    trivial

end FamGhz

end ArchytasZX
