/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamWalkEval

/-!
# Reading one of `2 ^ n` qubits at an address of `n` qubits

`L`: one copy for each address `v` compares the address with the digits of `v`, forms an AND with the
data qubit `v` by triangles and adds it to the target. `R`: the address as one number, shifted by `v`
in copy `v`, a half turn at (0, 1, 1) of address, data and target, between Fourier gates.
-/

namespace ArchytasZX

namespace FamQram

open IDiagram FamDiagram FamInc

/-- Index `16 v + 1` is the phase `-v k / 2 ^ n`, `16 v + 3` the phase `v k / 2 ^ n`, index 2 a half
turn at `1`, index 4 a half turn at `3`. -/
noncomputable def φq (n i k : ℕ) : ℝ :=
  if i = 2 then (if k = 1 then 1 / 2 else 0)
  else if i = 4 then (if k = 3 then 1 / 2 else 0)
  else if i % 16 = 1 then -(((i / 16 : ℕ) : ℝ) * k / ((2 ^ n : ℕ) : ℝ))
  else if i % 16 = 3 then ((i / 16 : ℕ) : ℝ) * k / ((2 ^ n : ℕ) : ℝ)
  else 0

/-- The circuit. -/
def L : IDiagram :=
  { nodes :=
      [⟨"Z0", fun n => upto n, .Z, fun _ _ => 1, fun _ _ => 0, fun n _ => [1] ++ List.replicate (2
         ^ n) 1, fun _ _ => [1]⟩,
       ⟨"Z1", fun n => upto (2 ^ n), .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1, 1], fun _ _ =>
         [1]⟩,
       ⟨"X2", fun n => upto (2 ^ n), .X, fun n _ => n, fun _ c => 16 * (c.getD 0 0) + 1, fun n _
         => [n], fun _ _ => []⟩,
       ⟨"S3", fun n => over (2 ^ n) (upto n), .S, fun _ _ => 1, fun _ c => c.getD 1 0, fun _ c =>
         [1, c.getD 1 0], fun _ c => [c.getD 1 0 + 1]⟩,
       ⟨"Z4", fun n => upto (2 ^ n), .Z, fun _ _ => 0, fun _ _ => 0, fun _ _ => [], fun _ _ =>
         [0]⟩,
       ⟨"X5", fun n => over (2 ^ n) (upto n), .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun
         _ _ => [1, 1]⟩,
       ⟨"X6", fun n => over (2 ^ n) (upto n), .X, fun _ _ => 1, fun _ _ => 2, fun _ _ => [1], fun
         _ _ => [1]⟩,
       ⟨"T7", fun n => over (2 ^ n) (upto n), .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun
         _ _ => [1]⟩,
       ⟨"Z8", fun n => upto (2 ^ n), .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun n _ =>
         [1] ++ List.replicate n 1⟩,
       ⟨"T9", fun n => upto (2 ^ n), .T, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ =>
         [1]⟩,
       ⟨"Ti10", fun n => upto (2 ^ n), .Ti, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ =>
         [1]⟩,
       ⟨"X11", fun _ => one, .X, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun n _ => [1] ++
         List.replicate (2 ^ n) 1⟩],
    wires :=
      [⟨"Z0.out1 - X5.in0", fun n => over (2 ^ n) (upto n), fun _ c => ⟨0, [c.getD 1 0], true,
         c.getD 0 0 + 1⟩, fun _ c => ⟨5, c, false, 0⟩⟩,
       ⟨"Z1.out1 - T9.in0", fun n => upto (2 ^ n), fun _ c => ⟨1, c, true, 1⟩, fun _ c => ⟨9, c,
         false, 0⟩⟩,
       ⟨"X2.out0 - S3.in0", fun n => over (2 ^ n) (ifSome n), fun _ c => ⟨2, [c.getD 0 0], true,
         0⟩, fun n c => ⟨3, [c.getD 0 0, n - 1], false, 0⟩⟩,
       ⟨"S3.out0 - X5.in1", fun n => over (2 ^ n) (upto n), fun _ c => ⟨3, c, true, 0⟩, fun _ c =>
         ⟨5, c, false, 1⟩⟩,
       ⟨"S3.out1 - Z4.in0", fun n => over (2 ^ n) (ifSome n), fun _ c => ⟨3, [c.getD 0 0, 0],
         true, 1⟩, fun _ c => ⟨4, [c.getD 0 0], false, 0⟩⟩,
       ⟨"X5.out0 - X6.in0", fun n => over (2 ^ n) (upto n), fun _ c => ⟨5, c, true, 0⟩, fun _ c =>
         ⟨6, c, false, 0⟩⟩,
       ⟨"X6.out0 - T7.in0", fun n => over (2 ^ n) (upto n), fun _ c => ⟨6, c, true, 0⟩, fun _ c =>
         ⟨7, c, false, 0⟩⟩,
       ⟨"T7.out0 - Z8.in1", fun n => over (2 ^ n) (upto n), fun _ c => ⟨7, c, true, 0⟩, fun _ c =>
         ⟨8, [c.getD 0 0], false, c.getD 1 0 + 1⟩⟩,
       ⟨"T9.out0 - Z8.in0", fun n => upto (2 ^ n), fun _ c => ⟨9, c, true, 0⟩, fun _ c => ⟨8, c,
         false, 0⟩⟩,
       ⟨"Z8.out0 - Ti10.in0", fun n => upto (2 ^ n), fun _ c => ⟨8, c, true, 0⟩, fun _ c => ⟨10,
         c, false, 0⟩⟩,
       ⟨"Ti10.out0 - X11.in1", fun n => upto (2 ^ n), fun _ c => ⟨10, c, true, 0⟩, fun _ c => ⟨11,
         [], false, c.getD 0 0 + 1⟩⟩,
       ⟨"S3.in0 - next S3.out1", fun n => over (2 ^ n) (upto (n - 1)), fun _ c => ⟨3, c, false,
         0⟩, fun _ c => ⟨3, [c.getD 0 0, c.getD 1 0 + 1], true, 1⟩⟩,
       ⟨"Z4.in0 - X2.out0", fun n => over (2 ^ n) (ifNone n), fun _ c => ⟨4, [c.getD 0 0], false,
         0⟩, fun _ c => ⟨2, [c.getD 0 0], true, 0⟩⟩],
    outs :=
      [⟨"Z0.out0", fun n => upto n, fun _ c => ⟨0, c, true, 0⟩⟩,
       ⟨"Z1.out0", fun n => upto (2 ^ n), fun _ c => ⟨1, c, true, 0⟩⟩,
       ⟨"X11.out0", fun _ => one, fun _ _ => ⟨11, [], true, 0⟩⟩],
    ins :=
      [⟨"Z0.in0", fun n => upto n, fun _ c => ⟨0, c, false, 0⟩⟩,
       ⟨"Z1.in0", fun n => upto (2 ^ n), fun _ c => ⟨1, c, false, 0⟩⟩,
       ⟨"X11.in0", fun _ => one, fun _ _ => ⟨11, [], false, 0⟩⟩] }

/-- The bound address, one shift and one phase for each `v`. -/
def R : IDiagram :=
  { nodes :=
      [⟨"Z0", fun _ => one, .Z, fun _ _ => 0, fun _ _ => 0, fun _ _ => [0], fun _ _ => []⟩,
       ⟨"B1", fun n => upto n, .B, fun _ _ => 1, fun _ c => c.getD 0 0, fun _ c => [c.getD 0 0 +
         1], fun _ c => [1, c.getD 0 0]⟩,
       ⟨"Z2", fun _ => one, .Z, fun n _ => n, fun _ _ => 0, fun n _ => [n] ++ List.replicate (2 ^
         n) n, fun n _ => [n]⟩,
       ⟨"X3", fun n => upto (2 ^ n), .X, fun n _ => n, fun _ c => 16 * (c.getD 0 0) + 3, fun n _
         => [n], fun n _ => [n]⟩,
       ⟨"Z4", fun n => upto (2 ^ n), .Z, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1, 1], fun _ _ =>
         [1]⟩,
       ⟨"B5", fun n => upto (2 ^ n), .B, fun n _ => n, fun _ _ => 1, fun n _ => [n + 1], fun n _
         => [n, 1]⟩,
       ⟨"B6", fun n => upto (2 ^ n), .B, fun n _ => n + 1, fun _ _ => 1, fun n _ => [n + 2], fun n
         _ => [n + 1, 1]⟩,
       ⟨"Z7", fun n => upto (2 ^ n), .Z, fun n _ => n + 2, fun _ _ => 4, fun _ _ => [], fun n _ =>
         [n + 2]⟩,
       ⟨"F8", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"Z9", fun _ => one, .Z, fun _ _ => 1, fun _ _ => 0, fun n _ => [1] ++ List.replicate (2 ^
         n) 1, fun _ _ => [1]⟩,
       ⟨"F10", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"F11", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"F12", fun _ => one, .F, fun _ _ => 1, fun _ _ => 0, fun _ _ => [1], fun _ _ => [1]⟩,
       ⟨"S13", fun n => upto n, .S, fun _ _ => 1, fun _ c => c.getD 0 0, fun _ c => [1, c.getD 0
         0], fun _ c => [c.getD 0 0 + 1]⟩,
       ⟨"Z14", fun _ => one, .Z, fun _ _ => 0, fun _ _ => 0, fun _ _ => [], fun _ _ => [0]⟩],
    wires :=
      [⟨"Z0.out0 - B1.in1", fun n => ifSome n, fun _ _ => ⟨0, [], true, 0⟩, fun _ _ => ⟨1, [0],
         false, 1⟩⟩,
       ⟨"B1.out0 - Z2.in0", fun n => ifSome n, fun n _ => ⟨1, [n - 1], true, 0⟩, fun _ _ => ⟨2,
         [], false, 0⟩⟩,
       ⟨"Z2.out0 - S13.in0", fun n => ifSome n, fun _ _ => ⟨2, [], true, 0⟩, fun n _ => ⟨13, [n -
         1], false, 0⟩⟩,
       ⟨"Z2.out1 - X3.in0", fun n => upto (2 ^ n), fun _ c => ⟨2, [], true, c.getD 0 0 + 1⟩, fun _
         c => ⟨3, c, false, 0⟩⟩,
       ⟨"X3.out0 - B5.in0", fun n => upto (2 ^ n), fun _ c => ⟨3, c, true, 0⟩, fun _ c => ⟨5, c,
         false, 0⟩⟩,
       ⟨"Z4.out1 - B5.in1", fun n => upto (2 ^ n), fun _ c => ⟨4, c, true, 1⟩, fun _ c => ⟨5, c,
         false, 1⟩⟩,
       ⟨"B5.out0 - B6.in0", fun n => upto (2 ^ n), fun _ c => ⟨5, c, true, 0⟩, fun _ c => ⟨6, c,
         false, 0⟩⟩,
       ⟨"Z9.out1 - B6.in1", fun n => upto (2 ^ n), fun _ c => ⟨9, [], true, c.getD 0 0 + 1⟩, fun _
         c => ⟨6, c, false, 1⟩⟩,
       ⟨"B6.out0 - Z7.in0", fun n => upto (2 ^ n), fun _ c => ⟨6, c, true, 0⟩, fun _ c => ⟨7, c,
         false, 0⟩⟩,
       ⟨"F8.out0 - Z9.in0", fun _ => one, fun _ c => ⟨8, c, true, 0⟩, fun _ c => ⟨9, c, false,
         0⟩⟩,
       ⟨"Z9.out0 - F10.in0", fun _ => one, fun _ c => ⟨9, c, true, 0⟩, fun _ c => ⟨10, c, false,
         0⟩⟩,
       ⟨"F10.out0 - F11.in0", fun _ => one, fun _ c => ⟨10, c, true, 0⟩, fun _ c => ⟨11, c, false,
         0⟩⟩,
       ⟨"F11.out0 - F12.in0", fun _ => one, fun _ c => ⟨11, c, true, 0⟩, fun _ c => ⟨12, c, false,
         0⟩⟩,
       ⟨"S13.out1 - Z14.in0", fun n => ifSome n, fun _ _ => ⟨13, [0], true, 1⟩, fun _ _ => ⟨14,
         [], false, 0⟩⟩,
       ⟨"B1.out0 - next B1.in1", fun n => upto (n - 1), fun _ c => ⟨1, c, true, 0⟩, fun _ c => ⟨1,
         [c.getD 0 0 + 1], false, 1⟩⟩,
       ⟨"Z0.out0 - Z2.in0", fun n => ifNone n, fun _ _ => ⟨0, [], true, 0⟩, fun _ _ => ⟨2, [],
         false, 0⟩⟩,
       ⟨"S13.in0 - next S13.out1", fun n => upto (n - 1), fun _ c => ⟨13, c, false, 0⟩, fun _ c =>
         ⟨13, [c.getD 0 0 + 1], true, 1⟩⟩,
       ⟨"Z14.in0 - Z2.out0", fun n => ifNone n, fun _ _ => ⟨14, [], false, 0⟩, fun _ _ => ⟨2, [],
         true, 0⟩⟩],
    outs :=
      [⟨"S13.out0", fun n => upto n, fun _ c => ⟨13, c, true, 0⟩⟩,
       ⟨"Z4.out0", fun n => upto (2 ^ n), fun _ c => ⟨4, c, true, 0⟩⟩,
       ⟨"F12.out0", fun _ => one, fun _ _ => ⟨12, [], true, 0⟩⟩],
    ins :=
      [⟨"B1.in0", fun n => upto n, fun _ c => ⟨1, c, false, 0⟩⟩,
       ⟨"Z4.in0", fun n => upto (2 ^ n), fun _ c => ⟨4, c, false, 0⟩⟩,
       ⟨"F8.in0", fun _ => one, fun _ _ => ⟨8, [], false, 0⟩⟩] }

/-! ## Every leg has one place -/

theorem m1 : [] ∈ one := mem_one.2 rfl

theorem mem_ou {c : List ℕ} {M N : ℕ} : c ∈ over M (upto N) ↔ ∃ v < M, ∃ j < N, c = [v, j] := by
  rw [mem_over]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_upto.1 hs
    exact ⟨v, hv, j, hj, rfl⟩
  · rintro ⟨v, hv, j, hj, rfl⟩
    exact ⟨v, hv, [j], mem_upto.2 ⟨j, hj, rfl⟩, rfl⟩

theorem mem_os {c : List ℕ} {M N : ℕ} : c ∈ over M (ifSome N) ↔ ∃ v < M, N ≠ 0 ∧ c = [v] := by
  rw [mem_over]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain ⟨h, rfl⟩ := mem_ifSome.1 hs
    exact ⟨v, hv, h, rfl⟩
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨v, hv, [], mem_ifSome.2 ⟨h, rfl⟩, rfl⟩

theorem mem_on {c : List ℕ} {M N : ℕ} : c ∈ over M (ifNone N) ↔ ∃ v < M, N = 0 ∧ c = [v] := by
  rw [mem_over]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain ⟨h, rfl⟩ := mem_ifNone.1 hs
    exact ⟨v, hv, h, rfl⟩
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨v, hv, [], mem_ifNone.2 ⟨h, rfl⟩, rfl⟩

/-- The place of a leg of `L`. -/
def locL (n : ℕ) (e : IEnd) : Place :=
  let c := e.copy
  let v := c.getD 0 0
  let j := c.getD 1 0
  let k := e.pos
  match e.node with
  | 0 => bif e.out then (if k = 0 then .out 0 c else .fst 0 [k - 1, v]) else .inp 0 c
  | 1 => bif e.out then (if k = 0 then .out 1 c else .fst 1 c) else .inp 1 c
  | 2 => if n = 0 then .snd 12 c else .fst 2 c
  | 3 => bif e.out then (if k = 0 then .fst 3 c else if j = 0 then .fst 4 [v] else .snd 11 [v, j - 1])
      else if j + 1 = n then .snd 2 [v] else .fst 11 c
  | 4 => if n = 0 then .fst 12 c else .snd 4 c
  | 5 => bif e.out then .fst 5 c else if k = 0 then .snd 0 c else .snd 3 c
  | 6 => bif e.out then .fst 6 c else .snd 5 c
  | 7 => bif e.out then .fst 7 c else .snd 6 c
  | 8 => bif e.out then .fst 9 c else if k = 0 then .snd 8 c else .snd 7 [v, k - 1]
  | 9 => bif e.out then .fst 8 c else .snd 1 c
  | 10 => bif e.out then .fst 10 c else .snd 9 c
  | _ => bif e.out then .out 2 [] else if k = 0 then .inp 2 [] else .snd 10 [k - 1]

/-- The place of a leg of `R`. -/
def locR (n : ℕ) (e : IEnd) : Place :=
  let c := e.copy
  let j := c.getD 0 0
  let k := e.pos
  match e.node with
  | 0 => if n = 0 then .fst 15 [] else .fst 0 []
  | 1 => bif e.out then (if j + 1 = n then .fst 1 [] else .fst 14 c)
      else if k = 0 then .inp 0 c else if j = 0 then .snd 0 [] else .snd 14 [j - 1]
  | 2 => bif e.out then (if k = 0 then (if n = 0 then .snd 17 [] else .fst 2 []) else .fst 3 [k - 1])
      else if n = 0 then .snd 15 [] else .snd 1 []
  | 3 => bif e.out then .fst 4 c else .snd 3 c
  | 4 => bif e.out then (if k = 0 then .out 1 c else .fst 5 c) else .inp 1 c
  | 5 => bif e.out then .fst 6 c else if k = 0 then .snd 4 c else .snd 5 c
  | 6 => bif e.out then .fst 8 c else if k = 0 then .snd 6 c else .snd 7 c
  | 7 => .snd 8 c
  | 8 => bif e.out then .fst 9 [] else .inp 2 []
  | 9 => bif e.out then (if k = 0 then .fst 10 [] else .fst 7 [k - 1]) else .snd 9 []
  | 10 => bif e.out then .fst 11 [] else .snd 10 []
  | 11 => bif e.out then .fst 12 [] else .snd 11 []
  | 12 => bif e.out then .out 2 [] else .snd 12 []
  | 13 => bif e.out then (if k = 0 then .out 0 c else if j = 0 then .fst 13 [] else .snd 16 [j - 1])
      else if j + 1 = n then .snd 2 [] else .fst 16 c
  | _ => if n = 0 then .fst 17 [] else .snd 13 []

/-- Names the word of a copy. -/
macro "wordq" h:ident : tactic => `(tactic|
  (simp only [mem_ou, mem_os, mem_on, mem_one, mem_upto, mem_ifSome, mem_ifNone] at $h:ident
   first
    | (obtain ⟨v, hv, j, hj, e⟩ := $h:ident; subst e)
    | (obtain ⟨v, hv, hn0, e⟩ := $h:ident; subst e)
    | (obtain ⟨j, hj, e⟩ := $h:ident; subst e)
    | (obtain ⟨hn0, e⟩ := $h:ident; subst e)
    | subst $h:ident))

/-- Membership of a word, a position in range, equality of legs or places. -/
macro "fitq" : tactic => `(tactic|
  first
    | exact mem_upto.2 ⟨_, by assumption, rfl⟩
    | exact mem_upto.2 ⟨_, by omega, rfl⟩
    | exact mem_ou.2 ⟨_, by assumption, _, by first | assumption | omega, rfl⟩
    | exact mem_os.2 ⟨_, by assumption, by omega, rfl⟩
    | exact mem_on.2 ⟨_, by assumption, by omega, rfl⟩
    | exact mem_ifSome.2 ⟨by omega, rfl⟩
    | exact mem_ifNone.2 ⟨by omega, rfl⟩
    | exact m1
    | (refine mem_ou.2 ⟨_, ?_, _, ?_, rfl⟩ <;>
        (try simp only [List.getD_cons_zero, List.getD_cons_succ] at *) <;> omega)
    | (refine mem_upto.2 ⟨_, ?_, rfl⟩
       (try simp only [List.getD_cons_zero, List.getD_cons_succ] at *)
       omega)
    | (try simp only [List.getD_cons_zero, List.getD_cons_succ] at *
       try simp [INode.side]
       try omega
       try (split_ifs <;> first | omega | (simp; done) | (simp; omega))))

theorem goodL (n : ℕ) : L.Good n := by
  refine Good.of_places (locL n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [L, nodup_one, nodup_upto, nodup_over]
  · simp [L, nodup_one, nodup_upto]
  · simp [L, nodup_one, nodup_upto]
  · simp [L, nodup_upto, nodup_over, nodup_ifSome, nodup_ifNone]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 3 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 3 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 13 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
      first
        | rfl
        | (fitq; done)
        | (simp only [locL]; fitq; done)
        | (simp only [locL, cond_true, cond_false]; split_ifs <;> fitq; done)
        | (simp_all [IDiagram.legDim, L, INode.side, List.getElem?_replicate]; done)
        | (show n = n - 1 + 1; omega)
        | (show 0 = n; omega)
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 12 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> wordq hc <;> cases o <;>
      simp [INode.side] at hk <;> simp only [locL, cond_true, cond_false] <;> (try split_ifs) <;>
      simp only [IDiagram.At] <;> refine ⟨_, rfl, ?_, ?_⟩ <;>  first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 12 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> first | trivial | exact ⟨rfl, rfl⟩

theorem goodR (n : ℕ) : R.Good n := by
  refine Good.of_places (locR n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [R, nodup_one, nodup_upto]
  · simp [R, nodup_one, nodup_upto]
  · simp [R, nodup_one, nodup_upto]
  · simp [R, nodup_one, nodup_upto, nodup_ifSome, nodup_ifNone]
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 3 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · rintro ⟨b, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 3 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩ <;> first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · rintro ⟨w, i⟩ hq s hs
    rw [List.mem_zipIdx_iff_getElem?] at hq
    simp only at hq
    have hi : i < 18 := (List.getElem?_eq_some_iff.1 hq).1
    interval_cases i <;> obtain rfl := Option.some.inj hq <;> wordq hs <;>
      refine ⟨⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ⟨⟨_, rfl, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
      first
        | rfl
        | (fitq; done)
        | (simp only [locR]; fitq; done)
        | (simp only [locR, cond_true, cond_false]; split_ifs <;> fitq; done)
        | (simp_all [IDiagram.legDim, R, INode.side, List.getElem?_replicate]; done)
        | (show n = n - 1 + 1; omega)
        | (show 0 = n; omega)
        | (show n - 1 + 1 = n; omega)
  · rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
    have ht : t < 15 := (List.getElem?_eq_some_iff.1 hx).1
    simp only at hx hc hk
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> wordq hc <;> cases o <;>
      simp [INode.side] at hk <;> simp only [locR, cond_true, cond_false] <;> (try split_ifs) <;>
      simp only [IDiagram.At] <;> refine ⟨_, rfl, ?_, ?_⟩ <;>
      first | rfl | (fitq; done) | (simp_all; done) | (simp_all; omega) | skip
  · intro x hx c hc
    obtain ⟨t, hx⟩ := List.mem_iff_getElem?.1 hx
    have ht : t < 15 := (List.getElem?_eq_some_iff.1 hx).1
    interval_cases t <;> obtain rfl := Option.some.inj hx <;> first | trivial | exact ⟨rfl, rfl⟩

end FamQram

end ArchytasZX
