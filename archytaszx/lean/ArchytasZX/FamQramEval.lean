/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamQram

/-!
# The entries of the address comparison circuit

`evalL`: address and data are unchanged, and the data qubit at the address is added to the target.
-/

namespace ArchytasZX

namespace FamQram

open IDiagram FamDiagram FamInc FamWalk

/-! ## Six blocks of slots -/

/-- `n` and `N` legs and one, twice. -/
def six (n N : ℕ) (f f' : ℕ → IEnd) (p : IEnd) (g g' : ℕ → IEnd) (q : IEnd) : List IEnd :=
  (List.range n).map f ++ ((List.range N).map f' ++ ([p] ++
    ((List.range n).map g ++ ((List.range N).map g' ++ [q]))))

theorem app_l {l l' : List IEnd} {i : ℕ} (h : i < l.length) : (l ++ l')[i]? = l[i]? :=
  List.getElem?_append_left h

theorem app_r {l l' : List IEnd} {m i : ℕ} (h : l.length = m) : (l ++ l')[m + i]? = l'[i]? := by
  subst h
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem map_at {f : ℕ → IEnd} {N j : ℕ} (h : j < N) : ((List.range N).map f)[j]? = some (f j) := by
  simp [h]

section Six

variable {n N : ℕ} {f f' : ℕ → IEnd} {p : IEnd} {g g' : ℕ → IEnd} {q : IEnd}

theorem six_at : (∀ j < n, (six n N f f' p g g' q)[j]? = some (f j)) ∧
    (∀ v < N, (six n N f f' p g g' q)[n + v]? = some (f' v)) ∧
    (six n N f f' p g g' q)[n + N]? = some p ∧
    (∀ j < n, (six n N f f' p g g' q)[n + (N + (1 + j))]? = some (g j)) ∧
    (∀ v < N, (six n N f f' p g g' q)[n + (N + (1 + (n + v)))]? = some (g' v)) ∧
    (six n N f f' p g g' q)[n + (N + (1 + (n + N)))]? = some q := by
  have l1 : ((List.range n).map f).length = n := by simp
  have l2 : ((List.range N).map f').length = N := by simp
  have l3 : ([p] : List IEnd).length = 1 := rfl
  have l4 : ((List.range n).map g).length = n := by simp
  have l5 : ((List.range N).map g').length = N := by simp
  unfold six
  refine ⟨fun j hj => ?_, fun v hv => ?_, ?_, fun j hj => ?_, fun v hv => ?_, ?_⟩
  · rw [app_l (by simpa using hj), map_at hj]
  · rw [app_r l1, app_l (by simpa using hv), map_at hv]
  · rw [app_r l1, ← Nat.add_zero N, app_r (by simpa using l2)]
    rfl
  · rw [app_r l1, app_r l2, app_r l3, app_l (by simpa using hj), map_at hj]
  · rw [app_r l1, app_r l2, app_r l3, app_r l4, app_l (by simpa using hv), map_at hv]
  · rw [app_r l1, app_r l2, app_r l3, app_r l4, ← Nat.add_zero N, app_r (by simpa using l5)]
    rfl

theorem six_length : (six n N f f' p g g' q).length = 2 * (n + N + 1) := by
  simp [six]; omega

theorem six_mem {e : IEnd} (he : e ∈ six n N f f' p g g' q) : (∃ j < n, e = f j) ∨
    (∃ v < N, e = f' v) ∨ e = p ∨ (∃ j < n, e = g j) ∨ (∃ v < N, e = g' v) ∨ e = q := by
  simpa [six, eq_comm] using he

theorem six_map {V : IEnd → ℕ} {σ : ℕ → ℕ} (h1 : ∀ j < n, V (f j) = σ j)
    (h2 : ∀ v < N, V (f' v) = σ (n + v)) (h3 : V p = σ (n + N))
    (h4 : ∀ j < n, V (g j) = σ (n + (N + (1 + j))))
    (h5 : ∀ v < N, V (g' v) = σ (n + (N + (1 + (n + v)))))
    (h6 : V q = σ (n + (N + (1 + (n + N))))) :
    (six n N f f' p g g' q).map V = (List.range (six n N f f' p g g' q).length).map σ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := six_at (n := n) (N := N) (f := f) (f' := f') (p := p) (g := g)
    (g' := g') (q := q)
  refine List.ext_getElem (by simp) fun i h h' => ?_
  have hi : i < (six n N f f' p g g' q).length := by simpa using h
  simp only [List.getElem_map, List.getElem_range]
  have e := List.getElem?_eq_getElem hi
  have hi' := hi
  rw [six_length] at hi'
  have key : ∀ {x : IEnd}, (six n N f f' p g g' q)[i]? = some x → V x = σ i →
      V (six n N f f' p g g' q)[i] = σ i := fun {x} hx hv => by
    rw [e, Option.some.injEq] at hx
    rw [hx, hv]
  by_cases c1 : i < n
  · exact key (a1 i c1) (h1 i c1)
  by_cases c2 : i < n + N
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c1)
    exact key (a2 v (by omega)) (h2 v (by omega))
  by_cases c3 : i = n + N
  · subst c3; exact key a3 h3
  by_cases c4 : i < n + N + 1 + n
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + (N + (1 + j)) := ⟨i - (n + N + 1), by omega⟩
    exact key (a4 j (by omega)) (h4 j (by omega))
  by_cases c5 : i < n + N + 1 + n + N
  · obtain ⟨v, rfl⟩ : ∃ v, i = n + (N + (1 + (n + v))) := ⟨i - (n + N + 1 + n), by omega⟩
    exact key (a5 v (by omega)) (h5 v (by omega))
  · obtain rfl : i = n + (N + (1 + (n + N))) := by omega
    exact key a6 h6

end Six

/-- Address digit `j`, data qubit `v` and target, at the outputs and at the inputs. -/
def ao (σ : ℕ → ℕ) (j : ℕ) : ℕ := σ j
def xo (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) : ℕ := σ (n + v)
def tO (n : ℕ) (σ : ℕ → ℕ) : ℕ := σ (n + 2 ^ n)
def ai (n : ℕ) (σ : ℕ → ℕ) (j : ℕ) : ℕ := σ (n + (2 ^ n + (1 + j)))
def xi (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) : ℕ := σ (n + (2 ^ n + (1 + (n + v))))
def ti (n : ℕ) (σ : ℕ → ℕ) : ℕ := σ (n + (2 ^ n + (1 + (n + 2 ^ n))))

/-- Address and data are unchanged. -/
def Same (n : ℕ) (σ : ℕ → ℕ) : Prop := (∀ j < n, ao σ j = ai n σ j) ∧ ∀ v < 2 ^ n, xo n σ v = xi n σ v

/-- The address as a number. -/
def ad (n : ℕ) (σ : ℕ → ℕ) : ℕ := lowVal 2 (ai n σ) n

/-! ## Digits of a number -/

def dig (v j : ℕ) : ℕ := v / 2 ^ j % 2

theorem dig_lt (v j : ℕ) : dig v j < 2 := Nat.mod_lt _ (by omega)

theorem dig_step (v j : ℕ) : v % 2 ^ (j + 1) = dig v j * 2 ^ j + v % 2 ^ j := by
  rw [Nat.mod_pow_succ, dig]; ring

theorem low_dig (v : ℕ) : ∀ n, lowVal 2 (dig v) n = v % 2 ^ n
  | 0 => by simp [lowVal, Nat.mod_one]
  | n + 1 => by rw [lowVal, low_dig v n, dig_step]

theorem dig_split {v j a b : ℕ} (h : v % 2 ^ (j + 1) = a * 2 ^ j + b) (hb : b < 2 ^ j) :
    a = dig v j ∧ b = v % 2 ^ j := by
  have hp : 0 < 2 ^ j := by positivity
  have hr := Nat.mod_lt v hp
  rw [dig_step] at h
  have h1 : (dig v j * 2 ^ j + v % 2 ^ j) / 2 ^ j = dig v j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (a * 2 ^ j + b) / 2 ^ j = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e : a = dig v j := by rw [← h2, ← h, h1]
  subst e
  exact ⟨rfl, by omega⟩

/-! ## Entries of the generators -/

theorem tX_state {D : ℕ} (hD : 0 < D) {φ : ℕ → ℝ} {s : ℕ}
    (hφ : ∀ k, φ k = -((s : ℝ) * k / (D : ℝ))) (o : ℕ) :
    tX D φ [o] [] = rt D * if o % D = s % D then 1 else 0 := by
  have h := tX_shift_by D hD s o 0
  rw [Nat.zero_add] at h
  rw [← h, show φ = fun k : ℕ => -((s : ℝ) * k / (D : ℝ)) from funext hφ]
  have h0 := rt_ne D hD
  unfold tX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (starRingEnd ℂ) (fou D 0 k) = (rt D)⁻¹ := by
    rw [fou_zero', map_inv₀]
    exact congrArg _ (Complex.conj_ofReal _)
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one, hc]
  field_simp

theorem rt_pow2 : ∀ n, rt (2 ^ n) = rt 2 ^ n
  | 0 => by simp [rt]
  | n + 1 => by
    rw [pow_succ, pow_succ, ← rt_pow2 n]
    simp only [rt, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

theorem tX_two {φ : ℕ → ℝ} (hφ : ∀ k, φ k = 0) (a b : ℕ) :
    tX 2 φ [(a + b) % 2] [a, b] = (rt 2)⁻¹ := by
  have h0 := rt_ne 2 (by omega)
  rw [tX_flat 2 (by omega) φ (fun k _ => by rw [hφ, ex_zero]), if_pos (by simp)]
  have h2 : ((2 : ℕ) : ℂ) = rt 2 * rt 2 := (rt_sq 2).symm
  rw [h2, show [(a + b) % 2].length + [a, b].length = 3 from rfl]
  field_simp

theorem tB_all {s t k a b : ℕ} (h : tB s t k a b ≠ 0) : a < s ∧ b < t ∧ k = a * t + b := by
  unfold tB at h
  by_contra h'
  exact h (if_neg h')

/-! ## The sum over the copies -/

abbrev P2 := ℕ × ℕ

def B2 : Finset P2 := Finset.range 2 ×ˢ Finset.range 2

theorem mem_B2 {p : P2} : p ∈ B2 ↔ p.1 < 2 ∧ p.2 < 2 := by simp [B2]

theorem tX_split (φ : ℕ → ℝ) (y z N : ℕ) (f : ℕ → ℕ) :
    tX 2 φ [y] (z :: (List.range N).map f) = ∑ k ∈ Finset.range 2,
      (ex (φ k) * fou 2 y k * (starRingEnd ℂ) (fou 2 z k)) *
        ∏ v ∈ Finset.range N, (starRingEnd ℂ) (fou 2 (f v) k) := by
  unfold tX
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_map,
    prod_list_range, Function.comp]
  ring

/-- An X spider that reads one value of every copy: the copies' sums fix these values. -/
theorem sum_target {N : ℕ} {t : ℕ → ℕ} {h : ℕ → P2 → ℂ} (ht : ∀ v < N, t v < 2)
    (hh : ∀ v < N, ∀ o < 2, ∑ w ∈ Finset.range 2, h v (o, w) = if o = t v then 1 else 0)
    (φ : ℕ → ℝ) (y z : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin N => B2),
      tX 2 φ [y] (z :: (List.range N).map fun v => (ofCopy 0 a v).1) *
        ∏ v ∈ Finset.range N, h v (ofCopy 0 a v) = tX 2 φ [y] (z :: (List.range N).map t) := by
  simp only [tX_split, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  congr 3
  rw [sum_copies N 0 B2 fun v p => (starRingEnd ℂ) (fou 2 p.1 k) * h v p]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hv := Finset.mem_range.1 hv
  rw [B2, Finset.sum_product]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun o ho => by rw [hh v hv o (Finset.mem_range.1 ho)]]
  simp [ht v hv]

/-! ## The circuit -/

section EvalL

variable {n : ℕ} {σ : ℕ → ℕ}

/-- `1` when digit `j` of the address is the one of `v`. -/
def ev (n : ℕ) (σ : ℕ → ℕ) (v j : ℕ) : ℕ := ((ai n σ j + dig v j) % 2 + 1) % 2

/-- The values of the legs of `L`: per copy the output of the inverse triangle and what it reads. -/
def VL (n : ℕ) (σ : ℕ → ℕ) (a : ℕ → P2) (e : IEnd) : ℕ :=
  let v := e.copy.getD 0 0
  let j := e.copy.getD 1 0
  match e.node with
  | 0 => ai n σ v
  | 1 => xi n σ v
  | 2 => v
  | 3 => bif e.out then (if e.pos = 0 then dig v j else v % 2 ^ j) else v % 2 ^ (j + 1)
  | 4 => 0
  | 5 => bif e.out then (ai n σ j + dig v j) % 2 else if e.pos = 0 then ai n σ j else dig v j
  | 6 => bif e.out then ev n σ v j else (ai n σ j + dig v j) % 2
  | 7 => bif e.out then (a v).2 else ev n σ v j
  | 8 => (a v).2
  | 9 => bif e.out then (a v).2 else xi n σ v
  | 10 => bif e.out then (a v).1 else (a v).2
  | _ => bif e.out then tO n σ else if e.pos = 0 then ti n σ else (a (e.pos - 1)).1

theorem slotsL (n : ℕ) : L.slots n = six n (2 ^ n) (fun j => ⟨0, [j], true, 0⟩)
    (fun v => ⟨1, [v], true, 0⟩) ⟨11, [], true, 0⟩ (fun j => ⟨0, [j], false, 0⟩)
    (fun v => ⟨1, [v], false, 0⟩) ⟨11, [], false, 0⟩ := by
  simp [IDiagram.slots, L, six, one, upto, List.map_map, Function.comp_def]

/-- The entries of copy `v`. -/
noncomputable def hL (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) (p : P2) : ℂ :=
  tTi p.1 p.2 * (tT p.2 (xi n σ v) * ∏ j ∈ Finset.range n, tT p.2 (ev n σ v j))

/-- What copy `v` adds to the target. -/
def tg (n : ℕ) (σ : ℕ → ℕ) (v : ℕ) : ℕ := cc (xi n σ v) (ev n σ v) n

theorem ev_lt (n : ℕ) (σ : ℕ → ℕ) (v j : ℕ) : ev n σ v j < 2 := Nat.mod_lt _ (by omega)

theorem sumL (hx : ∀ v < 2 ^ n, xi n σ v < 2) : ∀ v < 2 ^ n, ∀ o < 2,
    ∑ w ∈ Finset.range 2, hL n σ v (o, w) = if o = tg n σ v then 1 else 0 := fun v hv o ho =>
  sum_ctl (x := ev n σ v) (fun j _ => ev_lt n σ v j) (hx v hv) ho

/-- The entry of the target spider. -/
theorem col_target (n : ℕ) (V : IEnd → ℕ) : L.col n (powE 2 (φq n)) V 11 =
    tX 2 (φq n 0) [V ⟨11, [], true, 0⟩] (V ⟨11, [], false, 0⟩ ::
      (List.range (2 ^ n)).map fun v => V ⟨11, [], false, v + 1⟩) := by
  have e : (List.range ([1] ++ List.replicate (2 ^ n) 1).length).map
      (fun k => V ⟨11, [], false, k⟩) = V ⟨11, [], false, 0⟩ ::
        (List.range (2 ^ n)).map fun v => V ⟨11, [], false, v + 1⟩ := by
    have h : ([1] ++ List.replicate (2 ^ n) 1).length = 2 ^ n + 1 := by simp [Nat.add_comm]
    rw [h, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  show (one.map _).prod = _
  rw [prod_one]
  unfold INode.val
  simp only [ArchytasZX.val, powE, pow_one, List.map_id, List.length_singleton, List.range_one,
    List.map_cons, List.map_nil, id_eq]
  rw [e]

set_option maxHeartbeats 1000000 in
theorem weightL (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2) {a : ℕ → P2}
    (hB : ∀ v < 2 ^ n, a v ∈ B2) : L.weight n (powE 2 (φq n)) (VL n σ a) =
      tX 2 (φq n 0) [tO n σ] (ti n σ :: (List.range (2 ^ n)).map fun v => (a v).1) *
        ∏ v ∈ Finset.range (2 ^ n), hL n σ v (a v) := by
  have hN : 0 < 2 ^ n := by positivity
  set E := powE 2 (φq n) with hE
  set V := VL n σ a with hV
  have c0 : L.col n E V 0 = 1 := by
    show ((upto n).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun j hj => z_val rfl (fun _ => rfl) (ha j (Finset.mem_range.1 hj))
      (by simp) fun o k _ => rfl
  have c1 : L.col n E V 1 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v hv => z_val rfl (fun _ => rfl) (hx v (Finset.mem_range.1 hv))
      (by simp) fun o k _ => rfl
  have c2 : L.col n E V 2 = ∏ v ∈ Finset.range (2 ^ n), rt (2 ^ n) := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    refine Finset.prod_congr rfl fun v _ => ?_
    show tX (2 ^ n) (φq n (16 * v + 1)) [v] [] = _
    rw [tX_state hN (s := v) fun k => ?_, if_pos rfl, mul_one]
    have h1 : (16 * v + 1) % 16 = 1 := by omega
    have h2 : (16 * v + 1) / 16 = v := by omega
    simp only [φq, h1, h2, if_true]
    rw [if_neg (by omega), if_neg (by omega)]
  have c3 : L.col n E V 3 = 1 := by
    show ((over (2 ^ n) (upto n)).map _).prod = _; rw [prod_over]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [prod_upto]
    refine Finset.prod_eq_one fun j _ => ?_
    exact if_pos ⟨dig_lt v j, Nat.mod_lt _ (by positivity), dig_step v j⟩
  have c4 : L.col n E V 4 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v _ => z_val rfl (fun _ => rfl) (v := 0) Nat.one_pos (by simp)
      fun o k _ => rfl
  have c5 : L.col n E V 5 = ∏ v ∈ Finset.range (2 ^ n), ((rt 2)⁻¹) ^ n := by
    show ((over (2 ^ n) (upto n)).map _).prod = _; rw [prod_over]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [prod_upto]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans
      (by rw [Finset.prod_const, Finset.card_range])
    exact tX_two (φ := φq n 0) (fun _ => rfl) (ai n σ j) (dig v j)
  have c6 : L.col n E V 6 = 1 := by
    show ((over (2 ^ n) (upto n)).map _).prod = _; rw [prod_over]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [prod_upto]
    refine Finset.prod_eq_one fun j _ => ?_
    show tX 2 (φq n 2) [ev n σ v j] [(ai n σ j + dig v j) % 2] = 1
    rw [tX_pred (by omega) fun k hk => ?_, if_pos (by unfold ev; omega)]
    interval_cases k <;> simp [φq]
  have c7 : L.col n E V 7 = ∏ v ∈ Finset.range (2 ^ n), ∏ j ∈ Finset.range n,
      tT (a v).2 (ev n σ v j) := by
    show ((over (2 ^ n) (upto n)).map _).prod = _; rw [prod_over]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [prod_upto]; rfl
  have c8 : L.col n E V 8 = 1 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]
    exact Finset.prod_eq_one fun v hv => z_val rfl (fun _ => rfl)
      (mem_B2.1 (hB v (Finset.mem_range.1 hv))).2 (by simp) fun o k _ => rfl
  have c9 : L.col n E V 9 = ∏ v ∈ Finset.range (2 ^ n), tT (a v).2 (xi n σ v) := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]; rfl
  have c10 : L.col n E V 10 = ∏ v ∈ Finset.range (2 ^ n), tTi (a v).1 (a v).2 := by
    show ((upto (2 ^ n)).map _).prod = _; rw [prod_upto]; rfl
  have c11 : L.col n E V 11 =
      tX 2 (φq n 0) [tO n σ] (ti n σ :: (List.range (2 ^ n)).map fun v => (a v).1) := col_target n V
  have hr : (∏ v ∈ Finset.range (2 ^ n), rt (2 ^ n)) * ∏ v ∈ Finset.range (2 ^ n), ((rt 2)⁻¹) ^ n =
      1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [rt_pow2, ← mul_pow, mul_inv_cancel₀ (rt_ne 2 (by omega)), one_pow]
  rw [weight_col, show L.nodes.length = 12 from rfl]
  simp only [Finset.prod_range_succ (fun t => L.col n E V t), Finset.prod_range_zero, one_mul]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  simp only [hL, Finset.prod_mul_distrib, mul_one, one_mul]
  rw [hr]
  ring

theorem phase1 (n v k : ℕ) : φq n (16 * v + 1) k = -((v : ℝ) * k / ((2 ^ n : ℕ) : ℝ)) := by
  have h1 : (16 * v + 1) % 16 = 1 := by omega
  have h2 : (16 * v + 1) / 16 = v := by omega
  simp only [φq, h1, h2, if_true]
  rw [if_neg (by omega), if_neg (by omega)]

theorem consL (hS : Same n σ) (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2)
    {a : ℕ → P2} (hB : ∀ v < 2 ^ n, a v ∈ B2) : L.Cons n (powE 2 (φq n)) σ (VL n σ a) := by
  have p1 : ∀ {x : ℕ}, x < 2 → x < 2 ^ 1 := fun h => h
  refine ⟨?_, fun w hw s hs => ?_⟩
  · rw [slotsL]
    exact six_map (fun j hj => (hS.1 j hj).symm) (fun v hv => (hS.2 v hv).symm) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) rfl
  · obtain ⟨i, hw⟩ := List.mem_iff_getElem?.1 hw
    have hi : i < 13 := (List.getElem?_eq_some_iff.1 hw).1
    interval_cases i <;> obtain rfl := Option.some.inj hw
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs
      refine ⟨rfl, ?_⟩
      have e : L.legDim n ⟨0, [j], true, v + 1⟩ = 1 :=
        legDim_all (x := L.nodes[0]) rfl (by simp [L, INode.side]) (by simp [L, INode.side]; omega)
      show ai n σ j < 2 ^ L.legDim n ⟨0, [j], true, v + 1⟩
      rw [e]
      exact ha j hj
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, p1 (hx v hv)⟩
    · obtain ⟨v, hv, h, rfl⟩ := mem_os.1 hs
      refine ⟨?_, hv⟩
      show v = v % 2 ^ (n - 1 + 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h), Nat.mod_eq_of_lt hv]
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs; exact ⟨rfl, p1 (dig_lt v j)⟩
    · obtain ⟨v, hv, h, rfl⟩ := mem_os.1 hs
      have e : v % 2 ^ 0 = 0 := by rw [pow_zero, Nat.mod_one]
      exact ⟨e, Nat.mod_lt _ (by positivity)⟩
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs; exact ⟨rfl, p1 (Nat.mod_lt _ (by omega))⟩
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs; exact ⟨rfl, p1 (ev_lt n σ v j)⟩
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs; exact ⟨rfl, p1 (mem_B2.1 (hB v hv)).2⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, p1 (mem_B2.1 (hB v hv)).2⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, p1 (mem_B2.1 (hB v hv)).2⟩
    · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hs; exact ⟨rfl, p1 (mem_B2.1 (hB v hv)).1⟩
    · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hs; exact ⟨rfl, Nat.mod_lt _ (by positivity)⟩
    · obtain ⟨v, hv, h, rfl⟩ := mem_on.1 hs
      subst h
      obtain rfl : v = 0 := by simpa using hv
      exact ⟨rfl, Nat.one_pos⟩

/-- A nonzero assignment is one of `VL`, and address and data are unchanged. -/
theorem onlyL {U : IEnd → ℕ} (hU : L.Cons n (powE 2 (φq n)) σ U)
    (hne : L.weight n (powE 2 (φq n)) U ≠ 0) : Same n σ ∧ ∃ a : ℕ → P2, (∀ v < 2 ^ n, a v ∈ B2) ∧
      ∀ b : ℕ → P2, (∀ v < 2 ^ n, b v = a v) → ∀ e, L.Leg n e → U e = VL n σ b e := by
  have hN : 0 < 2 ^ n := by positivity
  have mu : ∀ {j N}, j < N → [j] ∈ upto N := fun hj => mem_upto.2 ⟨_, hj, rfl⟩
  have mo : ∀ {v j N}, v < 2 ^ n → j < N → [v, j] ∈ over (2 ^ n) (upto N) :=
    fun hv hj => mem_ou.2 ⟨_, hv, _, hj, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := six_at (n := n) (N := 2 ^ n) (f := fun j => ⟨0, [j], true, 0⟩)
    (f' := fun v => ⟨1, [v], true, 0⟩) (p := ⟨11, [], true, 0⟩) (g := fun j => ⟨0, [j], false, 0⟩)
    (g' := fun v => ⟨1, [v], false, 0⟩) (q := ⟨11, [], false, 0⟩)
  rw [← slotsL] at s1 s2 s3 s4 s5 s6
  have z0 : ∀ j < n, ∀ o k, k < ((L.nodes[0]).side n [j] o).length → U ⟨0, [j], o, k⟩ = ai n σ j :=
    fun j hj o k hk => z_from hne (t := 0) (x := L.nodes[0]) (o' := false) (k' := 0) rfl rfl (mu hj)
      (slot_val hU (s4 j hj)) Nat.one_pos o k hk
  have z1 : ∀ v < 2 ^ n, ∀ o k, k < ((L.nodes[1]).side n [v] o).length → U ⟨1, [v], o, k⟩ = xi n σ v :=
    fun v hv o k hk => z_from hne (t := 1) (x := L.nodes[1]) (o' := false) (k' := 0) rfl rfl (mu hv)
      (slot_val hU (s5 v hv)) Nat.one_pos o k hk
  have hS : Same n σ := ⟨fun j hj => (slot_val hU (s1 j hj)).symm.trans
    (z0 j hj true 0 (by simp [L, INode.side])), fun v hv => (slot_val hU (s2 v hv)).symm.trans
    (z1 v hv true 0 (by simp [L, INode.side]))⟩
  have w0 : ∀ v < 2 ^ n, ∀ j < n, U ⟨0, [j], true, v + 1⟩ = U ⟨5, [v, j], false, 0⟩ :=
    fun v hv j hj => hU.at (i := 0) rfl (mo hv hj)
  have w1 : ∀ v < 2 ^ n, U ⟨1, [v], true, 1⟩ = U ⟨9, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 1) rfl (mu hv)
  have w2 : ∀ v < 2 ^ n, n ≠ 0 → U ⟨2, [v], true, 0⟩ = U ⟨3, [v, n - 1], false, 0⟩ :=
    fun v hv h => hU.at (i := 2) rfl (mem_os.2 ⟨v, hv, h, rfl⟩)
  have w3 : ∀ v < 2 ^ n, ∀ j < n, U ⟨3, [v, j], true, 0⟩ = U ⟨5, [v, j], false, 1⟩ :=
    fun v hv j hj => hU.at (i := 3) rfl (mo hv hj)
  have w4 : ∀ v < 2 ^ n, n ≠ 0 → U ⟨3, [v, 0], true, 1⟩ = U ⟨4, [v], false, 0⟩ :=
    fun v hv h => hU.at (i := 4) rfl (mem_os.2 ⟨v, hv, h, rfl⟩)
  have w5 : ∀ v < 2 ^ n, ∀ j < n, U ⟨5, [v, j], true, 0⟩ = U ⟨6, [v, j], false, 0⟩ :=
    fun v hv j hj => hU.at (i := 5) rfl (mo hv hj)
  have w6 : ∀ v < 2 ^ n, ∀ j < n, U ⟨6, [v, j], true, 0⟩ = U ⟨7, [v, j], false, 0⟩ :=
    fun v hv j hj => hU.at (i := 6) rfl (mo hv hj)
  have w7 : ∀ v < 2 ^ n, ∀ j < n, U ⟨7, [v, j], true, 0⟩ = U ⟨8, [v], false, j + 1⟩ :=
    fun v hv j hj => hU.at (i := 7) rfl (mo hv hj)
  have w8 : ∀ v < 2 ^ n, U ⟨9, [v], true, 0⟩ = U ⟨8, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 8) rfl (mu hv)
  have w9 : ∀ v < 2 ^ n, U ⟨8, [v], true, 0⟩ = U ⟨10, [v], false, 0⟩ :=
    fun v hv => hU.at (i := 9) rfl (mu hv)
  have w10 : ∀ v < 2 ^ n, U ⟨10, [v], true, 0⟩ = U ⟨11, [], false, v + 1⟩ :=
    fun v hv => hU.at (i := 10) rfl (mu hv)
  have w11 : ∀ v < 2 ^ n, ∀ j < n - 1, U ⟨3, [v, j], false, 0⟩ = U ⟨3, [v, j + 1], true, 1⟩ :=
    fun v hv j hj => hU.at (i := 11) rfl (mo hv hj)
  have w12 : ∀ v < 2 ^ n, n = 0 → U ⟨4, [v], false, 0⟩ = U ⟨2, [v], true, 0⟩ :=
    fun v hv h => hU.at (i := 12) rfl (mem_on.2 ⟨v, hv, h, rfl⟩)
  have x4 : ∀ v < 2 ^ n, U ⟨4, [v], false, 0⟩ = 0 := fun v hv => by
    by_cases h : n = 0
    · have l : U ⟨4, [v], false, 0⟩ < 2 ^ 0 := hU.lt (i := 12) rfl (mem_on.2 ⟨v, hv, h, rfl⟩)
      simpa using l
    · have l : U ⟨3, [v, 0], true, 1⟩ < 2 ^ 0 := hU.lt (i := 4) rfl (mem_os.2 ⟨v, hv, h, rfl⟩)
      rw [← w4 v hv h]
      simpa using l
  have x2 : ∀ v < 2 ^ n, U ⟨2, [v], true, 0⟩ = v := fun v hv => by
    by_cases h : n = 0
    · rw [← w12 v hv h, x4 v hv]
      subst h
      have : v < 1 := hv
      omega
    · have l : U ⟨2, [v], true, 0⟩ < 2 ^ n := hU.lt (i := 2) rfl (mem_os.2 ⟨v, hv, h, rfl⟩)
      have g := col_ne hne (t := 2) rfl (mu hv)
      change tX (2 ^ n) (φq n (16 * v + 1)) [U ⟨2, [v], true, 0⟩] [] ≠ 0 at g
      rw [tX_state hN (phase1 n v)] at g
      by_contra h'
      refine g ?_
      rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt hv, if_neg h', mul_zero]
  have b3 : ∀ v < 2 ^ n, ∀ j < n, U ⟨3, [v, j], true, 1⟩ < 2 ^ j ∧ U ⟨3, [v, j], false, 0⟩ =
      U ⟨3, [v, j], true, 0⟩ * 2 ^ j + U ⟨3, [v, j], true, 1⟩ := fun v hv j hj => by
    have g := col_ne hne (t := 3) rfl (mo hv hj)
    exact (tB_all g).2
  have i3 : ∀ v < 2 ^ n, ∀ i, i < n → U ⟨3, [v, n - 1 - i], false, 0⟩ = v % 2 ^ (n - 1 - i + 1) := by
    intro v hv i
    induction i with
    | zero =>
      intro h
      rw [Nat.sub_zero, ← w2 v hv (by omega), x2 v hv, Nat.sub_add_cancel (by omega),
        Nat.mod_eq_of_lt hv]
    | succ i ih =>
      intro h
      have ih := ih (by omega)
      obtain ⟨l, e⟩ := b3 v hv (n - 1 - i) (by omega)
      rw [ih] at e
      have := (dig_split e l).2
      rw [w11 v hv _ (by omega), show n - 1 - (i + 1) + 1 = n - 1 - i by omega, this]
  have j3 : ∀ v < 2 ^ n, ∀ j < n, U ⟨3, [v, j], false, 0⟩ = v % 2 ^ (j + 1) := fun v hv j hj => by
    have := i3 v hv (n - 1 - j) (by omega)
    rwa [show n - 1 - (n - 1 - j) = j by omega] at this
  have o3 : ∀ v < 2 ^ n, ∀ j < n, U ⟨3, [v, j], true, 0⟩ = dig v j ∧ U ⟨3, [v, j], true, 1⟩ = v % 2 ^ j :=
    fun v hv j hj => by
      obtain ⟨l, e⟩ := b3 v hv j hj
      rw [j3 v hv j hj] at e
      exact dig_split e l
  have i5 : ∀ v < 2 ^ n, ∀ j < n, U ⟨5, [v, j], false, 0⟩ = ai n σ j := fun v hv j hj => by
    rw [← w0 v hv j hj]
    exact z0 j hj true (v + 1) (by simp [L, INode.side]; omega)
  have x5 : ∀ v < 2 ^ n, ∀ j < n, U ⟨5, [v, j], true, 0⟩ = (ai n σ j + dig v j) % 2 := fun v hv j hj => by
    have l : U ⟨5, [v, j], true, 0⟩ < 2 := hU.lt (i := 5) rfl (mo hv hj)
    have g := col_ne hne (t := 5) rfl (mo hv hj)
    change tX 2 (φq n 0) [U ⟨5, [v, j], true, 0⟩]
      [U ⟨5, [v, j], false, 0⟩, U ⟨5, [v, j], false, 1⟩] ≠ 0 at g
    have g := tX_ne (by omega) (fun _ => rfl) g
    rw [i5 v hv j hj, ← w3 v hv j hj, (o3 v hv j hj).1] at g
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at g
    rwa [Nat.mod_eq_of_lt l] at g
  have x6 : ∀ v < 2 ^ n, ∀ j < n, U ⟨6, [v, j], true, 0⟩ = ev n σ v j := fun v hv j hj => by
    have l : U ⟨6, [v, j], true, 0⟩ < 2 := hU.lt (i := 6) rfl (mo hv hj)
    have g := col_ne hne (t := 6) rfl (mo hv hj)
    change tX 2 (φq n 2) [U ⟨6, [v, j], true, 0⟩] [U ⟨6, [v, j], false, 0⟩] ≠ 0 at g
    rw [tX_pred (by omega) fun k hk => by interval_cases k <;> simp [φq], ← w5 v hv j hj,
      x5 v hv j hj] at g
    by_contra h'
    refine g (if_neg fun e => h' ?_)
    rwa [Nat.mod_eq_of_lt l] at e
  have z8 : ∀ v < 2 ^ n, ∀ o k, k < ((L.nodes[8]).side n [v] o).length →
      U ⟨8, [v], o, k⟩ = U ⟨8, [v], true, 0⟩ := fun v hv o k hk =>
    z_from hne (t := 8) (x := L.nodes[8]) (o' := true) (k' := 0) rfl rfl (mu hv) rfl Nat.one_pos o k hk
  refine ⟨hS, fun v => (U ⟨10, [v], true, 0⟩, U ⟨8, [v], true, 0⟩), fun v hv => mem_B2.2
    ⟨hU.lt (i := 10) rfl (mu hv), hU.lt (i := 9) rfl (mu hv)⟩, fun b hb => ?_⟩
  have b1 : ∀ v < 2 ^ n, U ⟨10, [v], true, 0⟩ = (b v).1 := fun v hv => by rw [hb v hv]
  have b2 : ∀ v < 2 ^ n, U ⟨8, [v], true, 0⟩ = (b v).2 := fun v hv => by rw [hb v hv]
  rintro ⟨t, c, o, k⟩ ⟨x, hx, hc, hk⟩
  have ht : t < 12 := (List.getElem?_eq_some_iff.1 hx).1
  simp only at hx hc hk
  interval_cases t <;> obtain rfl := Option.some.inj hx
  · obtain ⟨j, hj, rfl⟩ := mem_upto.1 hc; exact z0 j hj o k hk
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc; exact z1 v hv o k hk
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    subst hk; exact x2 v hv
  · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hc
    cases o <;> simp [INode.side] at hk
    · subst hk; exact j3 v hv j hj
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact (o3 v hv j hj).1
      · exact (o3 v hv j hj).2
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk
    subst hk; exact x4 v hv
  · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hc
    cases o <;> simp [INode.side] at hk
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact i5 v hv j hj
      · exact (w3 v hv j hj).symm.trans (o3 v hv j hj).1
    · subst hk; exact x5 v hv j hj
  · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact (w5 v hv j hj).symm.trans (x5 v hv j hj)
    · exact x6 v hv j hj
  · obtain ⟨v, hv, j, hj, rfl⟩ := mem_ou.1 hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact (w6 v hv j hj).symm.trans (x6 v hv j hj)
    · exact ((w7 v hv j hj).trans (z8 v hv false (j + 1) (by simp [L, INode.side]; omega))).trans (b2 v hv)
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc; exact (z8 v hv o k hk).trans (b2 v hv)
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact (w1 v hv).symm.trans (z1 v hv true 1 (by simp [L, INode.side]))
    · exact ((w8 v hv).trans (z8 v hv false 0 (by simp [L, INode.side]))).trans (b2 v hv)
  · obtain ⟨v, hv, rfl⟩ := mem_upto.1 hc
    cases o <;> simp [INode.side] at hk <;> subst hk
    · exact (w9 v hv).symm.trans (b2 v hv)
    · exact b1 v hv
  · rw [mem_one] at hc; subst hc
    cases o <;> simp [INode.side] at hk
    · rcases k with _ | v
      · exact slot_val hU s6
      · have hv : v < 2 ^ n := by omega
        exact (w10 v hv).symm.trans (b1 v hv)
    · subst hk; exact slot_val hU s3

theorem lowVal_congr {d : ℕ} {y y' : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j < n, y j = y' j) →
    lowVal d y n = lowVal d y' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [lowVal]
    rw [h n (by omega), lowVal_congr fun j hj => h j (by omega)]

/-- Only the copy at the address adds to the target. -/
theorem sum_tg (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2) :
    ((List.range (2 ^ n)).map (tg n σ)).sum = xi n σ (ad n σ) := by
  have hA : ad n σ < 2 ^ n := lowVal_lt ha
  have h1 : ∀ v < 2 ^ n, carry (ev n σ v) n = if v = ad n σ then 1 else 0 := fun v hv => by
    unfold carry
    refine if_congr ⟨fun h => ?_, fun h j hj => ?_⟩ rfl rfl
    · have : lowVal 2 (dig v) n = lowVal 2 (ai n σ) n := lowVal_congr fun j hj => by
        have := h j hj
        have := ha j hj
        have := dig_lt v j
        unfold ev at *
        omega
      rw [low_dig, Nat.mod_eq_of_lt hv] at this
      exact this
    · have e : lowVal 2 (dig v) n = lowVal 2 (ai n σ) n := by
        rw [low_dig, Nat.mod_eq_of_lt hv, h]; rfl
      have := lowVal_inj (fun j _ => dig_lt v j) ha e j hj
      have := ha j hj
      unfold ev
      omega
  have h2 : ∀ v ∈ Finset.range (2 ^ n), tg n σ v = if v = ad n σ then xi n σ (ad n σ) else 0 :=
    fun v hv => by
      have hv := Finset.mem_range.1 hv
      unfold tg cc
      rw [h1 v hv]
      have := hx _ hA
      by_cases h : v = ad n σ
      · subst h
        simp only [if_true]
        split_ifs <;> omega
      · simp [h]
  have h3 : ((List.range (2 ^ n)).map (tg n σ)).sum = ∑ v ∈ Finset.range (2 ^ n), tg n σ v := rfl
  rw [h3, Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hA)]

open Classical in
theorem evalL (ha : ∀ j < n, ai n σ j < 2) (hx : ∀ v < 2 ^ n, xi n σ v < 2) :
    rt 2 ^ 2 ^ n * (L.expand n).eval (powE 2 (φq n)) σ =
      if Same n σ ∧ tO n σ % 2 = (ti n σ + xi n σ (ad n σ)) % 2 then 1 else 0 := by
  have hS : ∀ {a : Fin (2 ^ n) → P2}, a ∈ Fintype.piFinset (fun _ : Fin (2 ^ n) => B2) →
      ∀ v < 2 ^ n, ofCopy 0 a v ∈ B2 := fun {a} ha v hv => by
    rw [ofCopy, dif_pos hv]
    exact Fintype.mem_piFinset.1 ha _
  rw [idx_eval (goodL n) _ σ (if Same n σ then Fintype.piFinset fun _ : Fin (2 ^ n) => B2 else ∅)
    fun a => VL n σ (ofCopy 0 a)]
  · by_cases h : Same n σ
    · rw [if_pos h, Finset.sum_congr rfl fun a h' => weightL ha hx (hS h'),
        sum_target (fun v _ => by unfold tg; exact cc_lt _ _ _) (sumL hx),
        tX_flat 2 (by omega) (φq n 0) (fun _ _ => ex_zero), List.sum_cons (a := ti n σ), sum_tg ha hx]
      have h0 := rt_ne 2 (by omega)
      have h2 : ((2 : ℕ) : ℂ) = rt 2 * rt 2 := (rt_sq 2).symm
      have e : [tO n σ].length + (ti n σ :: (List.range (2 ^ n)).map (tg n σ)).length = 2 ^ n + 2 := by
        simp; omega
      rw [e, h2]
      by_cases g : tO n σ % 2 = (ti n σ + xi n σ (ad n σ)) % 2
      · rw [if_pos (by simpa using g), if_pos ⟨h, g⟩, pow_add, inv_pow]
        have := pow_ne_zero (2 ^ n) h0
        field_simp
      · rw [if_neg (by simpa using g), if_neg fun g' => g g'.2, mul_zero, mul_zero]
    · rw [if_neg h, if_neg fun g => h g.1, Finset.sum_empty, mul_zero]
  · intro a h
    split_ifs at h with g
    · exact consL g ha hx (hS h)
    · simp at h
  · intro U hU hne
    obtain ⟨g, a, h, h'⟩ := onlyL hU hne
    exact ⟨fun v => a v, by rw [if_pos g]; exact Fintype.mem_piFinset.2 fun v => h v v.2,
      h' _ fun v hv => by rw [ofCopy, dif_pos hv]⟩
  · intro a _ b _ h
    funext v
    have m : [(v : ℕ)] ∈ upto (2 ^ n) := mem_upto.2 ⟨_, v.2, rfl⟩
    have e1 := h ⟨10, [v], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    have e2 := h ⟨8, [v], true, 0⟩ ⟨_, rfl, m, by simp [INode.side]⟩
    rw [← ofCopy_lt 0 a v, ← ofCopy_lt 0 b v]
    exact Prod.ext e1 e2

end EvalL

end FamQram

end ArchytasZX
