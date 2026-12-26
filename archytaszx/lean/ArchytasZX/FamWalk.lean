/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamInc
import ArchytasZX.IdxCount

/-!
# The coined walk step on a cycle of `2 ^ n` places

`L`: the Fourier gate on the coin, a ripple increment controlled on the coin and a ripple decrement
controlled on its negation. `R`: the gate, and `x - 1 + 2 c` on the bound register. `famWalk`: for
every `n ≥ 1` the two expansions are the same tensor up to their scalars.
-/

namespace ArchytasZX

namespace FamWalk

open IDiagram FamDiagram FamInc

/-- Index 1 is the phase `1/2` at `1`, index 2 the phase `k / 2 ^ n`. -/
noncomputable def φw (n : ℕ) : ℕ → ℕ → ℝ
  | 1, k => if k = 1 then 1 / 2 else 0
  | 2, k => k / ((2 ^ n : ℕ) : ℝ)
  | _, _ => 0

/-- The circuit. -/
def L : IDiagram :=
  { nodes :=
      [⟨"F0", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"Z1", fun n => upto n, .Z, fun _ _ => 1, fun _ _ => 0,
       fun n c => [1] ++ List.replicate (n - (c.getD 0 0 + 1)) 1, fun _ _ => [1]⟩,
       ⟨"X2", fun n => upto n, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1, 1]⟩,
       ⟨"Z3", fun n => upto n, .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1],
       fun _ c => List.replicate (c.getD 0 0) 1 ++ [1]⟩,
       ⟨"Ti4", fun n => upto n, .Ti, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"Z5", fun _ => one, .Z, fun _ _ => 1, fun _ _ => 0, fun n _ => [1] ++ List.replicate n 1,
       fun _ _ => [1]⟩,
       ⟨"T6", fun n => upto n, .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"T7", fun n => pairsTo n, .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"X8", fun n => upto n, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1, 1]⟩,
       ⟨"Z9", fun n => upto n, .Z, fun _ _ => 1, fun _ _ => 0,
       fun n c => [1] ++ List.replicate (n - (c.getD 0 0 + 1)) 1, fun _ _ => [1]⟩,
       ⟨"Z10", fun n => upto n, .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1],
       fun _ c => List.replicate (c.getD 0 0) 1 ++ [1]⟩,
       ⟨"Ti11", fun n => upto n, .Ti, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"Z12", fun _ => one, .Z, fun _ _ => 1, fun _ _ => 0, fun n _ => [1] ++ List.replicate n 1,
       fun _ _ => [1]⟩,
       ⟨"X13", fun n => upto n, .X, fun _ _ => 1, fun _ _ => 1, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"T14", fun n => upto n, .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"T15", fun n => pairsTo n, .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩],
      wires :=
      [⟨"F0.out0 - Z5.in0", fun _ => one, fun _ c => ⟨0, c, true, 0⟩, fun _ c => ⟨5, c, false, 0⟩⟩,
       ⟨"Z1.out0 - X2.in0", fun n => upto n, fun _ c => ⟨1, c, true, 0⟩, fun _ c => ⟨2, c, false,
       0⟩⟩,
       ⟨"Z1.out1 - T7.in0", fun n => pairsTo n, fun _ c => ⟨1, [c.getD 0 0], true,
       c.getD 1 0 - c.getD 0 0⟩, fun _ c => ⟨7, c, false, 0⟩⟩,
       ⟨"Ti4.out0 - X2.in1", fun n => upto n, fun _ c => ⟨4, c, true, 0⟩, fun _ c => ⟨2, c, false,
       1⟩⟩,
       ⟨"X2.out0 - X8.in0", fun n => upto n, fun _ c => ⟨2, c, true, 0⟩, fun _ c => ⟨8, c, false,
       0⟩⟩,
       ⟨"T7.out0 - Z3.in0", fun n => pairsTo n, fun _ c => ⟨7, c, true, 0⟩, fun _ c => ⟨3,
       [c.getD 1 0], false, c.getD 0 0⟩⟩,
       ⟨"T6.out0 - Z3.in1", fun n => upto n, fun _ c => ⟨6, c, true, 0⟩, fun _ c => ⟨3, c, false,
       c.getD 0 0⟩⟩,
       ⟨"Z3.out0 - Ti4.in0", fun n => upto n, fun _ c => ⟨3, c, true, 0⟩, fun _ c => ⟨4, c, false,
       0⟩⟩,
       ⟨"Z5.out0 - Z12.in0", fun _ => one, fun _ c => ⟨5, c, true, 0⟩, fun _ c => ⟨12, c, false,
       0⟩⟩,
       ⟨"Z5.out1 - T6.in0", fun n => upto n, fun _ c => ⟨5, [], true, c.getD 0 0 + 1⟩,
       fun _ c => ⟨6, c, false, 0⟩⟩,
       ⟨"Ti11.out0 - X8.in1", fun n => upto n, fun _ c => ⟨11, c, true, 0⟩, fun _ c => ⟨8, c,
       false, 1⟩⟩,
       ⟨"X8.out0 - Z9.in0", fun n => upto n, fun _ c => ⟨8, c, true, 0⟩, fun _ c => ⟨9, c, false,
       0⟩⟩,
       ⟨"Z9.out1 - T15.in0", fun n => pairsTo n, fun _ c => ⟨9, [c.getD 0 0], true,
       c.getD 1 0 - c.getD 0 0⟩, fun _ c => ⟨15, c, false, 0⟩⟩,
       ⟨"T15.out0 - Z10.in0", fun n => pairsTo n, fun _ c => ⟨15, c, true, 0⟩, fun _ c => ⟨10,
       [c.getD 1 0], false, c.getD 0 0⟩⟩,
       ⟨"T14.out0 - Z10.in1", fun n => upto n, fun _ c => ⟨14, c, true, 0⟩, fun _ c => ⟨10, c,
       false, c.getD 0 0⟩⟩,
       ⟨"Z10.out0 - Ti11.in0", fun n => upto n, fun _ c => ⟨10, c, true, 0⟩, fun _ c => ⟨11, c,
       false, 0⟩⟩,
       ⟨"Z12.out1 - X13.in0", fun n => upto n, fun _ c => ⟨12, [], true, c.getD 0 0 + 1⟩,
       fun _ c => ⟨13, c, false, 0⟩⟩,
       ⟨"X13.out0 - T14.in0", fun n => upto n, fun _ c => ⟨13, c, true, 0⟩, fun _ c => ⟨14, c,
       false, 0⟩⟩],
      outs :=
      [⟨"Z12.out0", fun _ => one, fun _ _ => ⟨12, [], true, 0⟩⟩,
       ⟨"Z9.out0", fun n => upto n, fun _ c => ⟨9, c, true, 0⟩⟩],
      ins :=
      [⟨"F0.in0", fun _ => one, fun _ _ => ⟨0, [], false, 0⟩⟩,
       ⟨"Z1.in0", fun n => upto n, fun _ c => ⟨1, c, false, 0⟩⟩] }

/-- The shift of the register by `2 c - 1`. -/
def R : IDiagram :=
  { nodes :=
      [⟨"Z0", fun _ => one, .Z, fun _ _ => 0, fun _ _ => 0, fun _ _ => [0], fun _ _ => []⟩,
       ⟨"B1", fun n => upto n, .B, fun _ _ => 1, fun _ c => c.getD 0 0,
       fun _ c => [c.getD 0 0 + 1], fun _ c => [1, c.getD 0 0]⟩,
       ⟨"F2", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"X3", fun _ => one, .X, fun n _ => n, fun _ _ => 2, fun n _ => [n], fun n _ => [n]⟩,
       ⟨"Z4", fun _ => one, .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1, 1, 1], fun _ _ => [1]⟩,
       ⟨"B5", fun n => upto (n - 1), .B, fun _ _ => 1, fun _ c => c.getD 0 0 + 1,
       fun _ c => [c.getD 0 0 + 2], fun _ c => [1, c.getD 0 0 + 1]⟩,
       ⟨"X6", fun n => upto (n - 1), .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => []⟩,
       ⟨"B7", fun n => upto (n - 1), .B, fun _ _ => 1, fun _ c => c.getD 0 0 + 1,
       fun _ c => [c.getD 0 0 + 2], fun _ c => [1, c.getD 0 0 + 1]⟩,
       ⟨"X8", fun n => upto (n - 1), .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => []⟩,
       ⟨"X9", fun _ => one, .X, fun n _ => n, fun _ _ => 0, fun n _ => [n], fun n _ => [n, n]⟩,
       ⟨"X10", fun _ => one, .X, fun n _ => n, fun _ _ => 0, fun n _ => [n], fun n _ => [n, n]⟩,
       ⟨"S11", fun n => upto n, .S, fun _ _ => 1, fun _ c => c.getD 0 0, fun _ c => [1,
       c.getD 0 0], fun _ c => [c.getD 0 0 + 1]⟩,
       ⟨"Z12", fun _ => one, .Z, fun _ _ => 0, fun _ _ => 0, fun _ _ => [], fun _ _ => [0]⟩],
      wires :=
      [⟨"Z0.out0 - B1.in1", fun _ => one, fun _ _ => ⟨0, [], true, 0⟩, fun _ _ => ⟨1, [0], false,
       1⟩⟩,
       ⟨"B1.out0 - X3.in0", fun _ => one, fun n _ => ⟨1, [n - 1], true, 0⟩, fun _ _ => ⟨3, [],
       false, 0⟩⟩,
       ⟨"F2.out0 - Z4.in0", fun _ => one, fun _ c => ⟨2, c, true, 0⟩, fun _ c => ⟨4, c, false, 0⟩⟩,
       ⟨"X3.out0 - X9.in0", fun _ => one, fun _ c => ⟨3, c, true, 0⟩, fun _ c => ⟨9, c, false, 0⟩⟩,
       ⟨"Z4.out1 - B5.in1", fun n => ifSome (n - 1), fun _ _ => ⟨4, [], true, 1⟩, fun _ _ => ⟨5,
       [0], false, 1⟩⟩,
       ⟨"Z4.out2 - B7.in1", fun n => ifSome (n - 1), fun _ _ => ⟨4, [], true, 2⟩, fun _ _ => ⟨7,
       [0], false, 1⟩⟩,
       ⟨"X6.out0 - B5.in0", fun n => upto (n - 1), fun _ c => ⟨6, c, true, 0⟩, fun _ c => ⟨5, c,
       false, 0⟩⟩,
       ⟨"B5.out0 - X9.in1", fun n => ifSome (n - 1), fun n _ => ⟨5, [n - 2], true, 0⟩,
       fun _ _ => ⟨9, [], false, 1⟩⟩,
       ⟨"X8.out0 - B7.in0", fun n => upto (n - 1), fun _ c => ⟨8, c, true, 0⟩, fun _ c => ⟨7, c,
       false, 0⟩⟩,
       ⟨"B7.out0 - X10.in1", fun n => ifSome (n - 1), fun n _ => ⟨7, [n - 2], true, 0⟩,
       fun _ _ => ⟨10, [], false, 1⟩⟩,
       ⟨"X9.out0 - X10.in0", fun _ => one, fun _ c => ⟨9, c, true, 0⟩, fun _ c => ⟨10, c, false,
       0⟩⟩,
       ⟨"X10.out0 - S11.in0", fun _ => one, fun _ _ => ⟨10, [], true, 0⟩, fun n _ => ⟨11, [n - 1],
       false, 0⟩⟩,
       ⟨"S11.out1 - Z12.in0", fun _ => one, fun _ _ => ⟨11, [0], true, 1⟩, fun _ _ => ⟨12, [],
       false, 0⟩⟩,
       ⟨"B1.out0 - next B1.in1", fun n => upto (n - 1), fun _ c => ⟨1, c, true, 0⟩, fun _ c => ⟨1,
       [c.getD 0 0 + 1], false, 1⟩⟩,
       ⟨"B5.out0 - next B5.in1", fun n => upto (n - 2), fun _ c => ⟨5, c, true, 0⟩, fun _ c => ⟨5,
       [c.getD 0 0 + 1], false, 1⟩⟩,
       ⟨"Z4.out1 - X9.in1", fun n => ifNone (n - 1), fun _ _ => ⟨4, [], true, 1⟩, fun _ _ => ⟨9,
       [], false, 1⟩⟩,
       ⟨"B7.out0 - next B7.in1", fun n => upto (n - 2), fun _ c => ⟨7, c, true, 0⟩, fun _ c => ⟨7,
       [c.getD 0 0 + 1], false, 1⟩⟩,
       ⟨"Z4.out2 - X10.in1", fun n => ifNone (n - 1), fun _ _ => ⟨4, [], true, 2⟩, fun _ _ => ⟨10,
       [], false, 1⟩⟩,
       ⟨"S11.in0 - next S11.out1", fun n => upto (n - 1), fun _ c => ⟨11, c, false, 0⟩,
       fun _ c => ⟨11, [c.getD 0 0 + 1], true, 1⟩⟩],
      outs :=
      [⟨"Z4.out0", fun _ => one, fun _ _ => ⟨4, [], true, 0⟩⟩,
       ⟨"S11.out0", fun n => upto n, fun _ c => ⟨11, c, true, 0⟩⟩],
      ins :=
      [⟨"F2.in0", fun _ => one, fun _ _ => ⟨2, [], false, 0⟩⟩,
       ⟨"B1.in0", fun n => upto n, fun _ c => ⟨1, c, false, 0⟩⟩] }

/-! ## Every leg has one place -/

/-- The place of a leg of `L`. -/
def locL (e : IEnd) : Place :=
  let c := e.copy
  let j := c.getD 0 0
  let k := e.pos
  match e.node with
  | 0 => bif e.out then .fst 0 c else .inp 0 c
  | 1 => bif e.out then (if k = 0 then .fst 1 c else .fst 2 [j, j + k]) else .inp 1 c
  | 2 => bif e.out then .fst 4 c else if k = 0 then .snd 1 c else .snd 3 c
  | 3 => bif e.out then .fst 7 c else if k < j then .snd 5 [k, j] else .snd 6 c
  | 4 => bif e.out then .fst 3 c else .snd 7 c
  | 5 => bif e.out then (if k = 0 then .fst 8 c else .fst 9 [k - 1]) else .snd 0 c
  | 6 => bif e.out then .fst 6 c else .snd 9 c
  | 7 => bif e.out then .fst 5 c else .snd 2 c
  | 8 => bif e.out then .fst 11 c else if k = 0 then .snd 4 c else .snd 10 c
  | 9 => bif e.out then (if k = 0 then .out 1 c else .fst 12 [j, j + k]) else .snd 11 c
  | 10 => bif e.out then .fst 15 c else if k < j then .snd 13 [k, j] else .snd 14 c
  | 11 => bif e.out then .fst 10 c else .snd 15 c
  | 12 => bif e.out then (if k = 0 then .out 0 c else .fst 16 [k - 1]) else .snd 8 c
  | 13 => bif e.out then .fst 17 c else .snd 16 c
  | 14 => bif e.out then .fst 14 c else .snd 17 c
  | _ => bif e.out then .fst 13 c else .snd 12 c

/-- The place of a leg of `R`. -/
def locR (n : ℕ) (e : IEnd) : Place :=
  let c := e.copy
  let j := c.getD 0 0
  let k := e.pos
  match e.node with
  | 0 => .fst 0 []
  | 1 => bif e.out then (if j + 1 = n then .fst 1 [] else .fst 13 c)
      else if k = 0 then .inp 1 c else if j = 0 then .snd 0 [] else .snd 13 [j - 1]
  | 2 => bif e.out then .fst 2 c else .inp 0 c
  | 3 => bif e.out then .fst 3 c else .snd 1 c
  | 4 => bif e.out then
      (if k = 0 then .out 0 c else if k = 1 then (if n = 1 then .fst 15 [] else .fst 4 [])
        else if n = 1 then .fst 17 [] else .fst 5 [])
      else .snd 2 c
  | 5 => bif e.out then (if j + 2 = n then .fst 7 [] else .fst 14 c)
      else if k = 0 then .snd 6 c else if j = 0 then .snd 4 [] else .snd 14 [j - 1]
  | 6 => .fst 6 c
  | 7 => bif e.out then (if j + 2 = n then .fst 9 [] else .fst 16 c)
      else if k = 0 then .snd 8 c else if j = 0 then .snd 5 [] else .snd 16 [j - 1]
  | 8 => .fst 8 c
  | 9 => bif e.out then .fst 10 c else if k = 0 then .snd 3 c else
      if n = 1 then .snd 15 [] else .snd 7 []
  | 10 => bif e.out then .fst 11 c else if k = 0 then .snd 10 c else
      if n = 1 then .snd 17 [] else .snd 9 []
  | 11 => bif e.out then (if k = 0 then .out 1 c else if j = 0 then .fst 12 [] else .snd 18 [j - 1])
      else if j + 1 = n then .snd 11 [] else .fst 18 c
  | _ => .snd 12 []

/-- Names the word of a copy. -/
macro "word" h:ident : tactic => `(tactic|
  (simp only [mem_one, mem_upto, mem_pairsTo, mem_ifSome, mem_ifNone] at $h:ident
   first
    | (obtain ⟨j, k', hjk, hk', e⟩ := $h:ident; subst e)
    | (obtain ⟨j, hj, e⟩ := $h:ident; subst e)
    | (obtain ⟨hn0, e⟩ := $h:ident; subst e)
    | subst $h:ident))

/-- Membership of a word, a position in range, equality of legs or places. -/
macro "fits" : tactic => `(tactic|
  (try simp [mem_one, mem_upto, mem_pairsTo, mem_ifSome, mem_ifNone, INode.side, Kind.fits]
   try simp only [List.getD_cons_zero] at *
   try omega
   try (split_ifs <;> first | omega | (simp; omega))))

theorem goodL (n : ℕ) : L.Good n := by
  refine Good.of_places locL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [L, nodup_one, nodup_upto, nodup_pairsTo]
  · simp [L, nodup_one, nodup_upto, nodup_pairsTo]
  · simp [L, nodup_one, nodup_upto, nodup_pairsTo]
  · simp [L, nodup_one, nodup_upto, nodup_pairsTo]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | fits
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | fits
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 18 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩,
        (legDim_all (a := 1) rfl ?_ ?_).trans (legDim_all (a := 1) rfl ?_ ?_).symm⟩ <;>
      first | rfl | (simp only [locL]; fits)
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 16 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> word hc <;> cases o <;>
      simp [INode.side] at hk <;> simp only [locL, cond_true, cond_false] <;> (try split_ifs) <;>
      simp only [IDiagram.At] <;> refine ⟨_, rfl, ?_, ?_⟩ <;> first | rfl | fits
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 16 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> first | trivial | exact ⟨rfl, rfl⟩

theorem goodR {n : ℕ} (hn : 0 < n) : R.Good n := by
  refine Good.of_places (locR n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [R, nodup_one, nodup_upto, nodup_ifSome, nodup_ifNone]
  · simp [R, nodup_one, nodup_upto, nodup_ifSome, nodup_ifNone]
  · simp [R, nodup_one, nodup_upto, nodup_ifSome, nodup_ifNone]
  · simp [R, nodup_one, nodup_upto, nodup_ifSome, nodup_ifNone]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | fits
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 2 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | fits
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 19 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> word hs <;>
      refine ⟨⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
      first
        | rfl
        | (simp only [locR]; fits; done)
        | (simp only [locR, cond_true, cond_false]; split_ifs <;> fits; done)
        | (simp [IDiagram.legDim, R, INode.side] <;> omega)
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 13 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> word hc <;> cases o <;>
      simp [INode.side] at hk <;> simp only [locR, cond_true, cond_false] <;> (try split_ifs) <;>
      simp only [IDiagram.At] <;> refine ⟨_, rfl, ?_, ?_⟩ <;> first | rfl | fits
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 13 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> first | trivial | exact ⟨rfl, rfl⟩

end FamWalk

end ArchytasZX
