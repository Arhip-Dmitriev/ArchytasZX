/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.PathSumNet
import ArchytasZX.Positional

/-!
# Labels of dimension 2^k as digit variables

A label of dimension `2^k` is `k` Boolean digit variables `dig l`, low digit first; `own` lists
each digit variable with its label and index (`ownOK`; `ownOK_tab` from one pass over a digit
table), and `dbits own σ` reads the digit
variables from label values. `sumOver_dbits` turns the network's sum over such labels into a
sum over their digits, and `z_frag_dig` gives a Z spider on `2^k` as a fragment: digit `j` of
every leg equal to an anchor leg's digit `j`, the phase table interpolated over the anchor
digits (checked by `tableOK`). `b_frag` and `s_frag` give the binder and splitter as digit
constraints, `f_frag_dig` and `x_frag_dig` give F and X on `2^k` with the digit products
`prodTerms` (`ex_prod_digits`: `ex (o j / 2^k)` from the terms with `a + b < k`), and `NetPSD`,
`NetPSD.eval_eq`, `equal_psd` and `equal_psd2` (one owner table per side, the final sums compared
by `val_agree` on the boundary digits) give a network's value as its fragments' path sum over digits.
-/

namespace ArchytasZX
namespace PSem

open Complex Finset

/-! ## Labels of dimension 2^k as digit variables -/

/-- `τ` with the variables `ds` set to the binary digits of `j`, low digit first. -/
def setBits : List ℕ → ℕ → (ℕ → ZMod 2) → ℕ → ZMod 2
  | [], _, τ => τ
  | x :: ds, j, τ => setBits ds (j / 2) (Function.update τ x ((j % 2 : ℕ) : ZMod 2))

theorem sum_setBits (G : (ℕ → ZMod 2) → ℂ) :
    ∀ (ds : List ℕ) (τ : ℕ → ZMod 2),
      ∑ j ∈ range (2 ^ ds.length), G (setBits ds j τ) = bsum ds G τ
  | [], τ => by simp [setBits, bsum]
  | x :: ds, τ => by
    rw [List.length_cons, pow_succ', sum_range_mul 2 (2 ^ ds.length)]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [setBits, bsum]
    have h0 : ∀ y, (0 + 2 * y) / 2 = y ∧ (0 + 2 * y) % 2 = 0 := by intro y; omega
    have h1 : ∀ y, (1 + 2 * y) / 2 = y ∧ (1 + 2 * y) % 2 = 1 := by intro y; omega
    simp only [fun y => (h0 y).1, fun y => (h0 y).2, fun y => (h1 y).1, fun y => (h1 y).2]
    rw [sum_setBits G ds, sum_setBits G ds]
    simp

theorem setBits_not (x : ℕ) : ∀ (ds : List ℕ) (j : ℕ) (τ : ℕ → ZMod 2), x ∉ ds →
    setBits ds j τ x = τ x
  | [], _, _, _ => rfl
  | y :: ds, j, τ, h => by
    simp only [setBits]
    rw [setBits_not x ds _ _ (fun e => h (List.mem_cons_of_mem _ e))]
    exact Function.update_of_ne (fun e : x = y => h (by rw [e]; exact List.mem_cons_self)) _ _

theorem setBits_idx : ∀ (ds : List ℕ) (j : ℕ) (τ : ℕ → ZMod 2), ds.Nodup →
    ∀ i (hi : i < ds.length), setBits ds j τ (ds.get ⟨i, hi⟩) = ((digit 2 i j : ℕ) : ZMod 2)
  | [], _, _, _, i, hi => by simp at hi
  | y :: ds, j, τ, hnd, i, hi => by
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [setBits]
    rcases i with _ | i
    · simp only [List.get_eq_getElem, List.getElem_cons_zero]
      rw [setBits_not y ds _ _ hy, Function.update_self]
      simp [digit]
    · simp only [List.get_eq_getElem, List.getElem_cons_succ]
      have hi' : i < ds.length := by simpa using hi
      have := setBits_idx ds (j / 2) (Function.update τ y ((j % 2 : ℕ) : ZMod 2)) hnd' i hi'
      simp only [List.get_eq_getElem] at this
      rw [this]
      have hd : digit 2 (i + 1) j = digit 2 i (j / 2) := by
        unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hd]

/-- A digit owner table: each digit variable with its label and digit index. -/
abbrev Own := List (ℕ × ℕ × ℕ)

/-- The Boolean assignment of digit variables read from label values. -/
def dbits (own : Own) (σ : ℕ → ℕ) (x : ℕ) : ZMod 2 :=
  match List.lookup x own with
  | some p => ((digit 2 p.2 (σ p.1) : ℕ) : ZMod 2)
  | none => 0

/-- Whether `own` lists exactly the digit variables `dig l` of the labels `labs`, each once. -/
def ownOK (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ) : Bool :=
  decide ((own.map Prod.fst).Nodup) && decide (labs.Nodup) &&
    own.all (fun e => decide (e.2.1 ∈ labs) && decide ((dig e.2.1)[e.2.2]? = some e.1)) &&
    labs.all (fun l => decide ((dig l).Nodup) &&
      (List.range (dig l).length).all fun i => decide ((((dig l)[i]?).bind fun x => List.lookup x own) =
        some (l, i)))

theorem mem_of_lookup {x : ℕ} {v : ℕ × ℕ} : ∀ {own : Own}, List.lookup x own = some v → (x, v) ∈ own
  | [], h => by simp at h
  | e :: own, h => by
    by_cases hx : x = e.1
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have : List.lookup x (e :: own) = List.lookup x own := by
        have hb : (x == e.1) = false := by simpa using hx
        simp only [List.lookup, hb]
      rw [this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem ownOK_lookup {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) {x l i : ℕ} (hx : List.lookup x own = some (l, i)) :
    l ∈ labs ∧ (dig l)[i]? = some x := by
  simp only [ownOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, hall⟩, _⟩ := h
  have hmem : (x, (l, i)) ∈ own := mem_of_lookup hx
  exact hall _ hmem

theorem ownOK_get {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) {l : ℕ} (hl : l ∈ labs) {i : ℕ} (hi : i < (dig l).length) :
    List.lookup ((dig l)[i]) own = some (l, i) := by
  simp only [ownOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨_, hlabs⟩ := h
  have := (hlabs l hl).2 i (List.mem_range.2 hi)
  rw [List.getElem?_eq_getElem hi] at this
  simpa using this

theorem ownOK_nodup {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) {l : ℕ} (hl : l ∈ labs) : (dig l).Nodup := by
  simp only [ownOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (h.2 l hl).1

/-- The owner rows of a label's digits `xs`, the first at index `i`. -/
def ownRow (l : ℕ) : ℕ → List ℕ → Own
  | _, [] => []
  | i, x :: xs => (x, (l, i)) :: ownRow l (i + 1) xs

/-- The owner table of the digit table `T`, label by label. -/
def ownRows (T : List (ℕ × List ℕ)) : Own := T.flatMap fun e => ownRow e.1 0 e.2

/-- Whether `own` and `labs` are the owner table and the labels of the digit table `T`, no
digit variable or label repeated. -/
def ownT (own : Own) (labs : List ℕ) (T : List (ℕ × List ℕ)) : Bool :=
  labs == T.map Prod.fst && own == ownRows T && nodupF ((own.map Prod.fst).map fold) && nodupF labs

theorem ownRow_keys (l : ℕ) : ∀ (i : ℕ) (xs : List ℕ), (ownRow l i xs).map Prod.fst = xs
  | _, [] => rfl
  | i, x :: xs => by simp [ownRow, ownRow_keys l (i + 1) xs]

theorem mem_ownRow (l : ℕ) : ∀ (i : ℕ) (xs : List ℕ) (x l' j : ℕ),
    (x, (l', j)) ∈ ownRow l i xs → l' = l ∧ i ≤ j ∧ xs[j - i]? = some x
  | _, [], _, _, _, h => by simp [ownRow] at h
  | i, y :: xs, x, l', j, h => by
    simp only [ownRow, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · simp
    · obtain ⟨h1, h2, h3⟩ := mem_ownRow l (i + 1) xs x l' j h
      refine ⟨h1, by omega, ?_⟩
      rw [show j - i = (j - (i + 1)) + 1 by omega]
      simpa using h3

theorem getElem_mem_ownRow (l : ℕ) : ∀ (i : ℕ) (xs : List ℕ) (k : ℕ) (hk : k < xs.length),
    (xs[k], (l, i + k)) ∈ ownRow l i xs
  | _, [], k, hk => by simp at hk
  | i, y :: xs, 0, _ => by simp [ownRow]
  | i, y :: xs, k + 1, hk => by
    have := getElem_mem_ownRow l (i + 1) xs k (by simpa using hk)
    simp only [ownRow, List.getElem_cons_succ, List.mem_cons]
    right
    rwa [show i + (k + 1) = i + 1 + k by omega]

theorem lookup_of_mem {β : Type*} : ∀ (own : List (ℕ × β)) (a : ℕ) (b : β),
    (own.map Prod.fst).Nodup → (a, b) ∈ own → own.lookup a = some b
  | [], _, _, _, h => by simp at h
  | e :: own, a, b, hnd, h => by
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 h with rfl | h
    · simp [List.lookup]
    · have hne : a ≠ e.1 := by
        intro hae
        exact hn (List.mem_map.2 ⟨(a, b), h, hae⟩)
      have hb : (a == e.1) = false := by simpa using hne
      simp only [List.lookup, hb]
      exact lookup_of_mem own a b hnd' h

/-- A binary search tree of digit lists by label. -/
inductive DigT where
  | leaf : DigT
  | node (l : DigT) (k : ℕ) (v : List ℕ) (r : DigT) : DigT

/-- The digit list of label `x` in `t`, `[]` when absent. -/
def DigT.find (x : ℕ) : DigT → List ℕ
  | .leaf => []
  | .node l k v r => bif x.blt k then l.find x else bif k.blt x then r.find x else v

/-- Whether `f` gives every entry's digit list of the digit table `T`. -/
def digAgree (T : List (ℕ × List ℕ)) (f : ℕ → List ℕ) : Bool := T.all fun e => f e.1 == e.2

theorem digAgree_get {T : List (ℕ × List ℕ)} {f : ℕ → List ℕ} (h : digAgree T f = true) :
    ∀ e ∈ T, f e.1 = e.2 := by
  simp only [digAgree, List.all_eq_true, beq_iff_eq] at h
  exact h

theorem ownOK_tabF (own : Own) (labs : List ℕ) (T : List (ℕ × List ℕ)) (f : ℕ → List ℕ)
    (h : ownT own labs T = true) (hf : digAgree T f = true) : ownOK own labs f = true := by
  simp only [ownT, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, ho⟩, hk⟩, hL⟩ := h
  have hk' := (nodupF_nodup _ hk).of_map _
  have hL' := nodupF_nodup _ hL
  subst hl ho
  have keys : (ownRows T).map Prod.fst = T.flatMap Prod.snd := by
    simp only [ownRows, List.map_flatMap, ownRow_keys]
  have hdig : ∀ e ∈ T, f e.1 = e.2 := digAgree_get hf
  have hown : ∀ e ∈ ownRows T, List.lookup e.1 (ownRows T) = some e.2 := fun e he =>
    lookup_of_mem _ e.1 e.2 hk' he
  simp only [ownOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hk', hL'⟩, ?_⟩, ?_⟩
  · rintro ⟨x, l, j⟩ he
    obtain ⟨e, heT, he'⟩ := List.mem_flatMap.1 he
    obtain ⟨rfl, -, hj⟩ := mem_ownRow _ _ _ x l j he'
    refine ⟨List.mem_map.2 ⟨e, heT, rfl⟩, ?_⟩
    rw [hdig e heT]
    simpa using hj
  · intro l hl
    obtain ⟨e, heT, rfl⟩ := List.mem_map.1 hl
    rw [hdig e heT]
    refine ⟨?_, ?_⟩
    · rw [keys] at hk'
      exact (List.nodup_flatMap.1 hk').1 e heT
    · intro i hi
      have hi' := List.mem_range.1 hi
      rw [List.getElem?_eq_getElem hi', Option.bind_some]
      have hm := getElem_mem_ownRow e.1 0 e.2 i hi'
      rw [zero_add] at hm
      exact hown _ (List.mem_flatMap.2 ⟨e, heT, hm⟩)

theorem ownOK_tab (own : Own) (labs : List ℕ) (T : List (ℕ × List ℕ))
    (h : ownT own labs T = true) : ownOK own labs (fun l => (T.lookup l).getD []) = true := by
  refine ownOK_tabF own labs T _ h ?_
  have hL : (T.map Prod.fst).Nodup := by
    simp only [ownT, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1 ▸ nodupF_nodup _ h.2
  simp only [digAgree, List.all_eq_true, beq_iff_eq]
  intro e he
  rw [lookup_of_mem T e.1 e.2 hL he]; rfl

/-- Whether the keys of the digit table `T` are a subsequence of those of `L` in order, each
with `D` of its `L` value equal to `2 ^` its digit count. -/
def dimsM (D : ℕ → ℕ) : List (ℕ × ℕ) → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | (a, k) :: L, (l, ds) :: T =>
    if a = l then D k == 2 ^ ds.length && dimsM D L T else dimsM D L ((l, ds) :: T)

theorem dimsM_sound (D : ℕ → ℕ) : ∀ (L : List (ℕ × ℕ)) (T : List (ℕ × List ℕ)),
    dimsM D L T = true → ∀ e ∈ T, ∃ k, (e.1, k) ∈ L ∧ D k = 2 ^ e.2.length
  | _, [], _, e, he => by simp at he
  | [], _ :: _, h, _, _ => by simp [dimsM] at h
  | (a, k) :: L, (l, ds) :: T, h, e, he => by
    unfold dimsM at h
    split_ifs at h with hal
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨k, by simp [hal], h.1⟩
      · obtain ⟨k', hk', hD⟩ := dimsM_sound D L T h.2 e he
        exact ⟨k', List.mem_cons_of_mem _ hk', hD⟩
    · obtain ⟨k', hk', hD⟩ := dimsM_sound D L _ h e he
      exact ⟨k', List.mem_cons_of_mem _ hk', hD⟩

/-- Whether `labs` are the labels of the digit table `T` and each has dimension `2 ^` its
digit count in `E`, by one merged pass over `E.labs`. -/
def dimsT (E : Env) (labs : List ℕ) (T : List (ℕ × List ℕ)) : Bool :=
  labs == T.map Prod.fst && nodupF (T.map Prod.fst) && nodupF (E.labs.map Prod.fst) &&
    dimsM E.dimv E.labs T

theorem dims_tab (E : Env) (labs : List ℕ) (T : List (ℕ × List ℕ))
    (h : dimsT E labs T = true) : ∀ l ∈ labs, labDim E l = 2 ^ ((T.lookup l).getD []).length := by
  simp only [dimsT, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, hT⟩, hL⟩, hm⟩ := h
  subst hl
  intro l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  obtain ⟨k, hk, hD⟩ := dimsM_sound E.dimv E.labs T hm e he
  unfold labDim
  rw [lookup_of_mem E.labs e.1 k (nodupF_nodup _ hL) hk,
    lookup_of_mem T e.1 e.2 (nodupF_nodup _ hT) he]
  exact hD

theorem dims_tabF (E : Env) (labs : List ℕ) (T : List (ℕ × List ℕ)) (f : ℕ → List ℕ)
    (h : dimsT E labs T = true) (hf : digAgree T f = true) :
    ∀ l ∈ labs, labDim E l = 2 ^ (f l).length := by
  have hd := dims_tab E labs T h
  simp only [dimsT, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, hT⟩, -⟩, -⟩ := h
  subst hl
  intro l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  rw [hd _ hl, lookup_of_mem T e.1 e.2 (nodupF_nodup _ hT) he, digAgree_get hf e he]
  rfl

theorem dbits_get {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) (σ : ℕ → ℕ) {l : ℕ} (hl : l ∈ labs) {i : ℕ}
    (hi : i < (dig l).length) : dbits own σ ((dig l)[i]) = ((digit 2 i (σ l) : ℕ) : ZMod 2) := by
  unfold dbits
  rw [ownOK_get h hl hi]

theorem dbits_update {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) (σ : ℕ → ℕ) {l : ℕ} (hl : l ∈ labs) (j : ℕ) :
    dbits own (Function.update σ l j) = setBits (dig l) j (dbits own σ) := by
  funext x
  have hnd := ownOK_nodup h hl
  by_cases hx : x ∈ dig l
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := setBits_idx (dig l) j (dbits own σ) hnd i hi
    simp only [List.get_eq_getElem] at this
    rw [this, dbits_get h _ hl hi, Function.update_self]
  · rw [setBits_not x _ _ _ hx]
    unfold dbits
    rcases hlk : List.lookup x own with _ | ⟨l', i⟩
    · rfl
    · obtain ⟨_, hget⟩ := ownOK_lookup h hlk
      have hne : l' ≠ l := by
        rintro rfl
        exact hx (List.mem_of_getElem? hget)
      simp only
      rw [Function.update_of_ne hne]

theorem sumOver_dbits (D : ℕ → ℕ) {own : Own} {labs : List ℕ} {dig : ℕ → List ℕ}
    (h : ownOK own labs dig = true) (g : (ℕ → ZMod 2) → ℂ) :
    ∀ L : List ℕ, (∀ l ∈ L, l ∈ labs) → (∀ l ∈ L, D l = 2 ^ (dig l).length) → ∀ σ,
      sumOver D L (fun σ' => g (dbits own σ')) σ = bsum (L.flatMap dig) g (dbits own σ)
  | [], _, _, σ => rfl
  | l :: L, hL, hD, σ => by
    simp only [sumOver, List.flatMap_cons]
    rw [hD l List.mem_cons_self, bsum_append]
    have ih := sumOver_dbits D h g L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (fun x hx => hD x (List.mem_cons_of_mem _ hx))
    simp only [ih, dbits_update h _ (hL l List.mem_cons_self)]
    exact sum_setBits _ _ _

/-- Values below `2^k` with equal first `k` digits are equal. -/
theorem eq_of_digits : ∀ (k v w : ℕ), v < 2 ^ k → w < 2 ^ k →
    (∀ i < k, digit 2 i v = digit 2 i w) → v = w
  | 0, v, w, hv, hw, _ => by simp at hv hw; omega
  | k + 1, v, w, hv, hw, h => by
    have h0 := h 0 (by omega)
    have hs : ∀ i < k, digit 2 i (v / 2) = digit 2 i (w / 2) := by
      intro i hi
      have := h (i + 1) (by omega)
      unfold digit at this ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have := eq_of_digits k (v / 2) (w / 2) (by rw [pow_succ] at hv; omega)
      (by rw [pow_succ] at hw; omega) hs
    simp only [digit, pow_zero, Nat.div_one] at h0
    omega

theorem digit_bit (i v : ℕ) : ((digit 2 i v : ℕ) : ZMod 2) = 0 ↔ digit 2 i v = 0 := by
  have := digit_lt 2 i v (by norm_num)
  rcases bit_cases _ this with e | e <;> rw [e] <;> decide

theorem bits_eq' (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    ((a : ZMod 2) + (b : ZMod 2) = 0) ↔ a = b := by
  rw [bits_eq a b ha hb]
  exact eq_comm

/-! ## Fragments over digits -/

/-- The digit-variable constraints `x + y = 0` of two digit lists. -/
def eqCons (xs ys : List ℕ) : List F2 := List.zipWith (fun x y => [[x], [y]]) xs ys

/-- Whether `ls`'s digit lists all have length `k`. -/
def lensOK (dig : ℕ → List ℕ) (k : ℕ) (ls : List ℕ) : Bool := ls.all fun l => decide ((dig l).length = k)

theorem tZ_val (d : ℕ) (φ : ℕ → ℝ) (v : ℕ) (vs : List ℕ) (hv : v < d) :
    tZ d φ (v :: vs) = if ∀ w ∈ vs, w = v then ex (φ v) else 0 := by
  unfold tZ
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [if_neg]
    simp only [List.mem_cons, forall_eq_or_imp, not_and]
    intro h
    exact absurd h.symm hb
  · intro h
    exact absurd (Finset.mem_range.2 hv) h

theorem pn_congr (τ τ' : ℕ → ZMod 2) :
    ∀ P : Poly, (∀ t ∈ P, ∀ x ∈ t.1, τ x = τ' x) → pn τ P = pn τ' P
  | [] => fun _ => rfl
  | t :: P => fun h => by
    rw [pn_cons, pn_cons, pn_congr τ τ' P (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    have : mz τ t.1 = mz τ' t.1 := by
      unfold mz
      congr 1
      exact List.map_congr_left fun x hx => h t List.mem_cons_self x hx
    rw [this]

/-- The anchor digit variables: digit `j` of label `as[j]`. -/
def anchorD (dig : ℕ → List ℕ) (as : List ℕ) : List ℕ := as.mapIdx fun j a => (dig a).getD j 0

/-- Whether `P` takes the value `ts[v]` (mod `M`) at the digits of every `v < 2^|ds|` on `ds`. -/
def tableOK (M : ℕ) (ds : List ℕ) (P : Poly) (ts : List ℕ) : Bool :=
  (List.range (2 ^ ds.length)).all fun v =>
    decide ((pn (setBits ds v fun _ => 0) P - (ts.getD v 0 : ℤ)) % M = 0)

/-- The Z spider's fragment over digits: digit `j` of each leg equal to the anchor's digit `j`,
the phase `P` over the anchor digits. -/
def zFragD (dig : ℕ → List ℕ) (as ls : List ℕ) (P : Poly) : Frag :=
  ⟨[], P, ls.flatMap fun l => eqCons (anchorD dig as) (dig l), 1⟩

theorem zFragD_c (dig : ℕ → List ℕ) (as ls : List ℕ) (P : Poly) : (zFragD dig as ls P).c = 1 :=
  rfl

theorem fz_pair (τ : ℕ → ZMod 2) (x y : ℕ) : fz τ [[x], [y]] = τ x + τ y := by simp [fz, mz]

theorem mem_eqCons_iff (τ : ℕ → ZMod 2) (xs ys : List ℕ) (h : xs.length = ys.length) :
    (∀ q ∈ eqCons xs ys, fz τ q = 0) ↔ ∀ i (hi : i < xs.length),
      τ (xs[i]) = τ (ys[i]'(h ▸ hi)) := by
  unfold eqCons
  constructor
  · intro H i hi
    have hmem : [[xs[i]], [ys[i]'(h ▸ hi)]] ∈ List.zipWith (fun x y => [[x], [y]]) xs ys := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by rw [List.length_zipWith]; exact lt_min hi (h ▸ hi), ?_⟩
      simp
    have := H _ hmem
    rw [fz_pair] at this
    exact z2_eq_of_add _ _ this
  · intro H q hq
    rw [List.mem_iff_getElem] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    simp only [List.length_zipWith, lt_min_iff] at hi
    simp only [List.getElem_zipWith, fz_pair]
    rw [H i hi.1]
    exact z2_add_self _

/-- `ex (φ v)` equals `ex` of `P / M` at the digits of `v` on `ds`, for every `v < 2^|ds|`. -/
def PhOK (M : ℕ) (ds : List ℕ) (P : Poly) (φ : ℕ → ℝ) : Prop :=
  ∀ v < 2 ^ ds.length, ex ((pn (setBits ds v fun _ => 0) P : ℝ) / M) = ex (φ v)

theorem phOK_of_table (M : ℕ) (hM : 0 < M) (ds : List ℕ) (P : Poly) (ts : List ℕ) (φ : ℕ → ℝ)
    (hph : ∀ v, φ v = ((ts.getD v 0 : ℕ) : ℝ) / M) (htab : tableOK M ds P ts = true) :
    PhOK M ds P φ := by
  intro v hv
  have := List.all_eq_true.1 htab v (List.mem_range.2 hv)
  simp only [decide_eq_true_eq] at this
  obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero this
  rw [hph]
  have e : (((ts.getD v 0 : ℕ) : ℝ)) = (((ts.getD v 0 : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [e]
  first
    | exact ex_peq hM ⟨r, by linarith⟩
    | exact ex_peq hM ⟨-r, by linarith⟩

/-! ## Phases given by an expression in the label value -/

/-- An integer polynomial in one variable: (exponent, coefficient) pairs. -/
abbrev UPoly := List (ℕ × ℤ)

/-- The value of `R` at `v`. -/
def uval (R : UPoly) (v : ℕ) : ℤ := (R.map fun t => t.2 * (v : ℤ) ^ t.1).sum

/-- The sum of the values `c` of the entries `(e, c)` of `S` with `e = v`. -/
def spv (S : List (ℕ × ℤ)) (v : ℕ) : ℤ := (S.map fun t => if v = t.1 then t.2 else 0).sum

/-- The product of two phase polynomials, monomials concatenated. -/
def mulP (A B : Poly) : Poly := A.flatMap fun a => B.map fun b => (a.1 ++ b.1, a.2 * b.2)

/-- `Σ 2^j x_j` over the digit variables `ds`, low digit first. -/
def linP : List ℕ → Poly
  | [] => []
  | x :: ds => ([x], 1) :: (linP ds).map fun t => (t.1, 2 * t.2)

/-- The `e`-th power of `L`. -/
def powP (L : Poly) : ℕ → Poly
  | 0 => [([], 1)]
  | e + 1 => mulP L (powP L e)

/-- `[x = b]` for a bit `b` over `M`: `x`, or `1 + (M - 1) x`. -/
def bitP (M x b : ℕ) : Poly := if b = 1 then [([x], 1)] else [([], 1), ([x], M - 1)]

/-- `[Σ 2^j x_j = e]` over the digit variables `ds`. -/
def indP (M : ℕ) : List ℕ → ℕ → Poly
  | [], _ => [([], 1)]
  | x :: ds, e => mulP (bitP M x (e % 2)) (indP M ds (e / 2))

/-- The terms of `Q`, each times `c mod M`. -/
def scaleZ (M : ℕ) (c : ℤ) (Q : Poly) : Poly := Q.map fun p => (p.1, (c % (M : ℤ)).toNat * p.2)

/-- `uval R + spv S` at the label value `Σ 2^j x_j` over `ds`, as a phase polynomial over `M`. -/
def expandRS (M : ℕ) (ds : List ℕ) (R : UPoly) (S : List (ℕ × ℤ)) : Poly :=
  (R.flatMap fun t => scaleZ M t.2 (powP (linP ds) t.1)) ++
    (S.flatMap fun t => scaleZ M t.2 (indP M ds t.1))

theorem peq_mul2 {M : ℕ} {a b c d : ℤ} (h1 : peq M a b) (h2 : peq M c d) :
    peq M (a * c) (b * d) := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨k, hk⟩ := h2
  exact ⟨n * d + b * k + n * k * M, by rw [hn, hk]; ring⟩

theorem pn_map_scale (σ : ℕ → ZMod 2) (c : ℕ) :
    ∀ P : Poly, pn σ (P.map fun t => (t.1, c * t.2)) = c * pn σ P
  | [] => by simp [pn]
  | t :: P => by
    simp only [List.map_cons, pn_cons, pn_map_scale σ c P]
    push_cast
    ring

theorem pn_scaleZ (σ : ℕ → ZMod 2) (M : ℕ) (hM : 0 < M) (c : ℤ) (Q : Poly) :
    peq M (pn σ (scaleZ M c Q)) (c * pn σ Q) := by
  unfold scaleZ
  rw [pn_map_scale]
  have hnn : 0 ≤ c % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  rw [Int.toNat_of_nonneg hnn]
  refine ⟨-(c / M) * pn σ Q, ?_⟩
  linear_combination (pn σ Q) * Int.mul_ediv_add_emod c (M : ℤ)

theorem pn_map_mul (σ : ℕ → ZMod 2) (a : Mono × ℕ) :
    ∀ B : Poly, pn σ (B.map fun b => (a.1 ++ b.1, a.2 * b.2)) = a.2 * zq (mz σ a.1) * pn σ B
  | [] => by simp [pn]
  | b :: B => by
    simp only [List.map_cons, pn_cons, pn_map_mul σ a B, mz_append, zq_mul]
    push_cast
    ring

theorem pn_mulP (σ : ℕ → ZMod 2) (B : Poly) : ∀ A : Poly, pn σ (mulP A B) = pn σ A * pn σ B
  | [] => by simp [mulP, pn]
  | a :: A => by
    have h := pn_mulP σ B A
    simp only [mulP, List.flatMap_cons] at h ⊢
    rw [pn_append, pn_map_mul, h, pn_cons]
    ring

theorem pn_powP (σ : ℕ → ZMod 2) (L : Poly) : ∀ e : ℕ, pn σ (powP L e) = pn σ L ^ e
  | 0 => by simp [powP, pn, mz, zq]
  | e + 1 => by rw [powP, pn_mulP, pn_powP σ L e, pow_succ']

theorem pn_linP : ∀ (ds : List ℕ) (v : ℕ) (τ : ℕ → ZMod 2), ds.Nodup → v < 2 ^ ds.length →
    pn (setBits ds v τ) (linP ds) = v
  | [], v, τ, _, hv => by
    have : v = 0 := by simpa using hv
    simp [linP, pn, this]
  | x :: ds, v, τ, hnd, hv => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have hv' : v / 2 < 2 ^ ds.length := by
      rw [List.length_cons, pow_succ] at hv; omega
    simp only [linP, setBits, pn_cons, pn_map_scale, pn_linP ds _ _ hnd' hv']
    simp only [mz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [setBits_not x ds _ _ hx, Function.update_self, zq_bit _ (Nat.mod_lt _ (by norm_num))]
    have := Nat.mod_add_div v 2
    push_cast
    omega

theorem pn_bitP (σ : ℕ → ZMod 2) (M x v b : ℕ) (hM : 0 < M) (hb : b < 2)
    (hx : σ x = ((v % 2 : ℕ) : ZMod 2)) :
    peq M (pn σ (bitP M x b)) (if v % 2 = b then 1 else 0) := by
  have hz : zq (σ x) = ((v % 2 : ℕ) : ℤ) := by
    rw [hx]; exact zq_bit _ (Nat.mod_lt _ (by norm_num))
  have z1 : zq 1 = 1 := by decide
  have h1 : pn σ [([x], 1)] = zq (σ x) := by
    simp only [pn_cons, pn_nil, mz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, add_zero, Nat.cast_one, one_mul]
  have h0 : pn σ [([], 1), ([x], M - 1)] = 1 + ((M - 1 : ℕ) : ℤ) * zq (σ x) := by
    simp only [pn_cons, pn_nil, mz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, add_zero, Nat.cast_one, one_mul, z1]
  have hc : ((M - 1 : ℕ) : ℤ) = M - 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one v with h | h
  · rw [bitP, if_neg (by norm_num), h0, hz, h, if_pos rfl]; exact ⟨0, by push_cast; ring⟩
  · rw [bitP, if_neg (by norm_num), h0, hz, h, if_neg (by norm_num), hc]
    exact ⟨1, by push_cast; ring⟩
  · rw [bitP, if_pos rfl, h1, hz, h, if_neg (by norm_num)]; exact ⟨0, by push_cast; ring⟩
  · rw [bitP, if_pos rfl, h1, hz, h, if_pos rfl]; exact ⟨0, by push_cast; ring⟩

theorem pn_indP (M : ℕ) (hM : 0 < M) : ∀ (ds : List ℕ) (v e : ℕ) (τ : ℕ → ZMod 2), ds.Nodup →
    v < 2 ^ ds.length → e < 2 ^ ds.length →
    peq M (pn (setBits ds v τ) (indP M ds e)) (if v = e then 1 else 0)
  | [], v, e, τ, _, hv, he => by
    have h1 : v = 0 := by simpa using hv
    have h2 : e = 0 := by simpa using he
    subst h1; subst h2
    simpa [indP, pn, mz, zq] using peq_refl M 1
  | x :: ds, v, e, τ, hnd, hv, he => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.length_cons, pow_succ] at hv he
    have hv' : v / 2 < 2 ^ ds.length := by omega
    have he' : e / 2 < 2 ^ ds.length := by omega
    simp only [indP, setBits, pn_mulP]
    have hb := pn_bitP (setBits ds (v / 2) (Function.update τ x ((v % 2 : ℕ) : ZMod 2))) M x v
      (e % 2) hM (Nat.mod_lt _ (by norm_num))
      (by rw [setBits_not x ds _ _ hx, Function.update_self])
    have hi := pn_indP M hM ds (v / 2) (e / 2) (Function.update τ x ((v % 2 : ℕ) : ZMod 2)) hnd'
      hv' he'
    refine peq_trans (peq_mul2 hb hi) ?_
    have hve : (v % 2 = e % 2 ∧ v / 2 = e / 2) ↔ v = e := by omega
    by_cases h1 : v % 2 = e % 2 <;> by_cases h2 : v / 2 = e / 2 <;>
      simp only [h1, h2, if_true, if_false] <;>
      first
        | (rw [if_pos (hve.1 ⟨h1, h2⟩)]; exact peq_refl M _)
        | (rw [if_neg (fun h => by omega)]; simpa using peq_refl M 0)

theorem pn_flatMap_peq (σ : ℕ → ZMod 2) (M : ℕ) {α : Type} (f : α → Poly) (g : α → ℤ) :
    ∀ l : List α, (∀ a ∈ l, peq M (pn σ (f a)) (g a)) →
      peq M (pn σ (l.flatMap f)) ((l.map g).sum)
  | [], _ => by simpa [pn] using peq_refl M 0
  | a :: l, h => by
    simp only [List.flatMap_cons, pn_append, List.map_cons, List.sum_cons]
    exact peq_add (h a List.mem_cons_self)
      (pn_flatMap_peq σ M f g l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem pn_expandRS (M : ℕ) (hM : 0 < M) (ds : List ℕ) (hnd : ds.Nodup) (R : UPoly)
    (S : List (ℕ × ℤ)) (hS : S.all (fun t => decide (t.1 < 2 ^ ds.length)) = true) (v : ℕ)
    (hv : v < 2 ^ ds.length) :
    peq M (pn (setBits ds v fun _ => 0) (expandRS M ds R S)) (uval R v + spv S v) := by
  set τ := setBits ds v fun _ => 0
  unfold expandRS
  rw [pn_append]
  refine peq_add ?_ ?_
  · unfold uval
    refine pn_flatMap_peq τ M _ _ R (fun t _ => ?_)
    refine peq_trans (pn_scaleZ τ M hM _ _) ?_
    rw [pn_powP, pn_linP ds v _ hnd hv]
    exact peq_refl M _
  · unfold spv
    refine pn_flatMap_peq τ M _ _ S (fun t htS => ?_)
    refine peq_trans (pn_scaleZ τ M hM _ _) ?_
    have ht : t.1 < 2 ^ ds.length := by simpa using List.all_eq_true.1 hS t htS
    have := peq_mul t.2 (pn_indP M hM ds v t.1 (fun _ => 0) hnd hv ht)
    refine peq_trans this ?_
    split_ifs <;> simpa using peq_refl M _

/-- A phase vector `R + S` at the label value has fragment phase `P` on `ds` when `P` and the
expansion of `R + S` over `ds` have one normal form. -/
theorem phOK_of_expr (M : ℕ) (hM : 0 < M) (ds : List ℕ) (hnd : ds.Nodup) (P : Poly) (R : UPoly)
    (S : List (ℕ × ℤ)) (hS : S.all (fun t => decide (t.1 < 2 ^ ds.length)) = true)
    (φ : ℕ → ℝ) (hφ : ∀ v, φ v = ((uval R v + spv S v : ℤ) : ℝ) / M)
    (heq : normP M P = normP M (expandRS M ds R S)) : PhOK M ds P φ := by
  intro v hv
  set τ := setBits ds v fun _ => 0
  have h1 := pn_normP τ M P
  have h2 := pn_normP τ M (expandRS M ds R S)
  rw [heq] at h1
  have h3 := pn_expandRS M hM ds hnd R S hS v hv
  have h4 : peq M (pn τ P) (uval R v + spv S v) := by
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    obtain ⟨c, hc⟩ := h3
    exact ⟨b - a + c, by linear_combination hb - ha + hc⟩
  rw [hφ]
  exact ex_peq hM h4

theorem z_frag_digP (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hk : n.kind = .Z) (k : ℕ) (hd : E.dimv n.dim = 2 ^ k)
    (hlabs : ∀ l ∈ n.outs ++ n.ins, l ∈ labs) (hlen : lensOK dig k (n.outs ++ n.ins) = true)
    (as : List ℕ) (has : as.length = k) (hasl : ∀ a ∈ as, a ∈ n.outs ++ n.ins)
    (l0 : ℕ) (hl0 : l0 ∈ n.outs ++ n.ins)
    (M : ℕ) (P : Poly) (hφ : PhOK M (anchorD dig as) P (E.phase n.ph))
    (hnd : (anchorD dig as).Nodup)
    (hPv : P.all (fun t => t.1.all fun x => decide (x ∈ anchorD dig as)) = true) :
    ArchytasZX.val E σ n = fval M (zFragD dig as (n.outs ++ n.ins) P) (dbits own σ) := by
  set ls := n.outs ++ n.ins with hls
  have hlen' : ∀ l ∈ ls, (dig l).length = k := by
    intro l hl
    simpa [lensOK] using (List.all_eq_true.1 hlen) l hl
  have hσk : ∀ l ∈ ls, σ l < 2 ^ k := fun l hl => (hlen' l hl) ▸ hσ l (hlabs l hl)
  have hv : ArchytasZX.val E σ n = tZ (2 ^ k) (E.phase n.ph) (σ l0 :: ls.map σ) := by
    unfold ArchytasZX.val
    rw [hk]
    simp only [hd, List.map_append]
    apply tZ_congr
    intro x
    simp only [List.mem_cons, ← List.map_append]
    constructor
    · exact Or.inr
    · rintro (rfl | hx)
      · exact List.mem_map.2 ⟨l0, hl0, rfl⟩
      · exact hx
  rw [hv, tZ_val _ _ _ _ (hσk l0 hl0)]
  have hal : (anchorD dig as).length = k := by simp [anchorD, has]
  have hanc : ∀ j (hj : j < k), (anchorD dig as)[j]'(hal ▸ hj) =
      (dig (as[j]'(has ▸ hj)))[j]'(by
        rw [hlen' _ (hasl _ (List.getElem_mem (has ▸ hj)))]; exact hj) := by
    intro j hj
    have hlj : j < (dig (as[j]'(has ▸ hj))).length := by
      rw [hlen' _ (hasl _ (List.getElem_mem (has ▸ hj)))]; exact hj
    simp only [anchorD, List.getElem_mapIdx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlj, Option.getD_some]
  have hdb : ∀ l (hl : l ∈ ls) j (hj : j < k),
      dbits own σ ((dig l)[j]'(by rw [hlen' l hl]; exact hj)) =
      ((digit 2 j (σ l) : ℕ) : ZMod 2) := by
    intro l hl j hj
    exact dbits_get hown σ (hlabs l hl) _
  have hdba : ∀ j (hj : j < k), dbits own σ ((anchorD dig as)[j]'(hal ▸ hj)) =
      ((digit 2 j (σ (as[j]'(has ▸ hj))) : ℕ) : ZMod 2) := by
    intro j hj
    rw [hanc j hj]
    exact hdb _ (hasl _ (List.getElem_mem (has ▸ hj))) j hj
  have hcond : (∀ q ∈ (zFragD dig as ls P).cons, fz (dbits own σ) q = 0) ↔
      ∀ w ∈ ls.map σ, w = σ l0 := by
    simp only [zFragD, List.mem_flatMap, forall_exists_index, and_imp]
    have hpair : ∀ l ∈ ls, (∀ q ∈ eqCons (anchorD dig as) (dig l), fz (dbits own σ) q = 0) ↔
        ∀ j < k, digit 2 j (σ (as.getD j 0)) = digit 2 j (σ l) := by
      intro l hl
      rw [mem_eqCons_iff _ _ _ (by rw [hal, hlen' l hl])]
      constructor
      · intro H j hj
        have := H j (hal ▸ hj)
        rw [hdba j hj, hdb l hl j hj] at this
        have e1 := digit_lt 2 j (σ (as[j]'(has ▸ hj))) (by norm_num)
        have e2 := digit_lt 2 j (σ l) (by norm_num)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (has ▸ hj), Option.getD_some]
        rcases bit_cases _ e1 with a | a <;> rcases bit_cases _ e2 with b | b <;>
          rw [a, b] at this ⊢ <;> first | rfl | exact absurd this (by decide)
      · intro H j hj
        have hj' : j < k := hal ▸ hj
        rw [hdba j hj', hdb l hl j hj']
        have := H j hj'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (has ▸ hj'), Option.getD_some]
          at this
        rw [this]
    constructor
    · intro H w hw
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
      have h1 := (hpair l hl).1 fun q hq => H q l hl hq
      have h2 := (hpair l0 hl0).1 fun q hq => H q l0 hl0 hq
      exact eq_of_digits k _ _ (hσk l hl) (hσk l0 hl0) fun j hj => (h1 j hj).symm.trans (h2 j hj)
    · intro H q l hl hq
      refine (hpair l hl).2 (fun j hj => ?_) q hq
      have ha : as.getD j 0 ∈ ls := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (has ▸ hj), Option.getD_some]
        exact hasl _ (List.getElem_mem (has ▸ hj))
      rw [H _ (List.mem_map.2 ⟨_, ha, rfl⟩), H _ (List.mem_map.2 ⟨l, hl, rfl⟩)]
  unfold fval val
  simp only [bsum, summand, List.append_nil, zFragD]
  have hcond' := hcond
  simp only [zFragD] at hcond'
  rw [if_congr hcond' rfl rfl]
  split_ifs with hc
  · rw [one_mul]
    -- the phase at the anchor digits of σ l0
    have hset : ∀ x ∈ anchorD dig as, dbits own σ x = setBits (anchorD dig as) (σ l0)
        (fun _ => 0) x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hj' : j < k := hal ▸ hj
      have := setBits_idx (anchorD dig as) (σ l0) (fun _ => 0) hnd j hj
      simp only [List.get_eq_getElem] at this
      rw [this, hdba j hj']
      have ha : as[j]'(has ▸ hj') ∈ ls := hasl _ (List.getElem_mem (has ▸ hj'))
      rw [hc _ (List.mem_map.2 ⟨_, ha, rfl⟩)]
    have hpn : pn (dbits own σ) P = pn (setBits (anchorD dig as) (σ l0) fun _ => 0) P := by
      apply pn_congr
      intro t ht x hx
      apply hset
      have := List.all_eq_true.1 hPv t ht
      simpa using List.all_eq_true.1 this x hx
    rw [hpn]
    have hv0 : σ l0 < 2 ^ (anchorD dig as).length := by rw [hal]; exact hσk l0 hl0
    first
      | exact hφ (σ l0) hv0
      | exact (hφ (σ l0) hv0).symm
  · rfl

theorem z_frag_dig (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hk : n.kind = .Z) (k : ℕ) (hd : E.dimv n.dim = 2 ^ k)
    (hlabs : ∀ l ∈ n.outs ++ n.ins, l ∈ labs) (hlen : lensOK dig k (n.outs ++ n.ins) = true)
    (as : List ℕ) (has : as.length = k) (hasl : ∀ a ∈ as, a ∈ n.outs ++ n.ins)
    (l0 : ℕ) (hl0 : l0 ∈ n.outs ++ n.ins)
    (M : ℕ) (hM : 0 < M) (P : Poly) (ts : List ℕ)
    (hph : ∀ v, E.phase n.ph v = ((ts.getD v 0 : ℕ) : ℝ) / M)
    (htab : tableOK M (anchorD dig as) P ts = true)
    (hnd : (anchorD dig as).Nodup)
    (hPv : P.all (fun t => t.1.all fun x => decide (x ∈ anchorD dig as)) = true) :
    ArchytasZX.val E σ n = fval M (zFragD dig as (n.outs ++ n.ins) P) (dbits own σ) :=
  z_frag_digP E σ own labs dig hown hσ n hk k hd hlabs hlen as has hasl l0 hl0 M P
    (phOK_of_table M hM _ P ts _ hph htab) hnd hPv


theorem digit_hi (q j a b : ℕ) (hb : b < 2 ^ q) : digit 2 (q + j) (b + 2 ^ q * a) = digit 2 j a := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hb, zero_add]

/-- The binder's or splitter's fragment: the whole label's digits equal the low part's digits
then the high part's. -/
def bFrag (dig : ℕ → List ℕ) (k a b : ℕ) : Frag := ⟨[], [], eqCons (dig k) (dig b ++ dig a), 1⟩

theorem bFrag_c (dig : ℕ → List ℕ) (k a b : ℕ) : (bFrag dig k a b).c = 1 := rfl

theorem b_cond (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ) (hown : ownOK own labs dig = true)
    (σ : ℕ → ℕ) (p q k a b : ℕ) (hk : k ∈ labs) (ha : a ∈ labs) (hb : b ∈ labs)
    (hka : (dig k).length = q + p) (hla : (dig a).length = p) (hlb : (dig b).length = q)
    (hσk : σ k < 2 ^ (q + p)) (hσa : σ a < 2 ^ p) (hσb : σ b < 2 ^ q) :
    (∀ c ∈ eqCons (dig k) (dig b ++ dig a), fz (dbits own σ) c = 0) ↔ σ k = σ a * 2 ^ q + σ b := by
  rw [mem_eqCons_iff _ _ _ (by rw [hka, List.length_append, hla, hlb])]
  have hw : σ a * 2 ^ q + σ b < 2 ^ (q + p) := by
    rw [pow_add]
    have : σ a * 2 ^ q + σ b < (σ a + 1) * 2 ^ q := by nlinarith
    calc σ a * 2 ^ q + σ b < (σ a + 1) * 2 ^ q := this
      _ ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_right _ hσa
      _ = 2 ^ q * 2 ^ p := by ring
  have hdig : ∀ i (hi : i < q + p),
      ((digit 2 i (σ k) : ℕ) : ZMod 2) = dbits own σ ((dig b ++ dig a)[i]'(by
        rw [List.length_append, hla, hlb]; exact hi)) ↔
      digit 2 i (σ k) = digit 2 i (σ a * 2 ^ q + σ b) := by
    intro i hi
    have hrhs : dbits own σ ((dig b ++ dig a)[i]'(by rw [List.length_append, hla, hlb]; exact hi)) =
        ((digit 2 i (σ a * 2 ^ q + σ b) : ℕ) : ZMod 2) := by
      by_cases hiq : i < q
      · rw [List.getElem_append_left (by rw [hlb]; exact hiq), dbits_get hown σ hb]
        rw [show σ a * 2 ^ q + σ b = σ b + 2 ^ q * σ a by ring,
          digit_low 2 q i (σ b) (σ a) (by norm_num) hiq hσb]
      · have hj : i - q < (dig a).length := by rw [hla]; omega
        rw [List.getElem_append_right (by rw [hlb]; omega)]
        simp only [hlb]
        rw [dbits_get hown σ ha hj]
        rw [show σ a * 2 ^ q + σ b = σ b + 2 ^ q * σ a by ring,
          show i = q + (i - q) by omega, digit_hi q (i - q) (σ a) (σ b) hσb]
        simp
    rw [hrhs]
    have e1 := digit_lt 2 i (σ k) (by norm_num)
    have e2 := digit_lt 2 i (σ a * 2 ^ q + σ b) (by norm_num)
    rcases bit_cases _ e1 with x | x <;> rcases bit_cases _ e2 with y | y <;> rw [x, y] <;> decide
  constructor
  · intro H
    apply eq_of_digits (q + p) _ _ hσk hw
    intro i hi
    have := H i (by rw [hka]; exact hi)
    rw [dbits_get hown σ hk] at this
    exact (hdig i hi).1 this
  · intro H i hi
    have hi' : i < q + p := by rw [← hka]; exact hi
    rw [dbits_get hown σ hk]
    exact (hdig i hi').2 (by rw [H])

theorem b_frag (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hkind : n.kind = .B) (p q : ℕ) (hd : E.dimv n.dim = 2 ^ p)
    (ht : E.dimv n.ph = 2 ^ q) (k a b : ℕ) (ho : n.outs = [k]) (hi : n.ins = [a, b])
    (hk : k ∈ labs) (ha : a ∈ labs) (hb : b ∈ labs)
    (hka : (dig k).length = q + p) (hla : (dig a).length = p) (hlb : (dig b).length = q)
    (M : ℕ) : ArchytasZX.val E σ n = fval M (bFrag dig k a b) (dbits own σ) := by
  have hσk : σ k < 2 ^ (q + p) := hka ▸ hσ k hk
  have hσa : σ a < 2 ^ p := hla ▸ hσ a ha
  have hσb : σ b < 2 ^ q := hlb ▸ hσ b hb
  have hv : ArchytasZX.val E σ n = tB (2 ^ p) (2 ^ q) (σ k) (σ a) (σ b) := by
    unfold ArchytasZX.val
    rw [hkind, ho, hi]
    simp only [hd, ht, List.map_cons, List.map_nil]
  rw [hv]
  unfold fval val bFrag tB
  simp only [bsum, summand, List.append_nil, pn_nil, Int.cast_zero, zero_div, ex_zero, mul_one]
  rw [if_congr (b_cond own labs dig hown σ p q k a b hk ha hb hka hla hlb hσk hσa hσb) rfl rfl]
  simp [hσa, hσb]

theorem s_frag (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hkind : n.kind = .S) (p q : ℕ) (hd : E.dimv n.dim = 2 ^ p)
    (ht : E.dimv n.ph = 2 ^ q) (k a b : ℕ) (ho : n.outs = [a, b]) (hi : n.ins = [k])
    (hk : k ∈ labs) (ha : a ∈ labs) (hb : b ∈ labs)
    (hka : (dig k).length = q + p) (hla : (dig a).length = p) (hlb : (dig b).length = q)
    (M : ℕ) : ArchytasZX.val E σ n = fval M (bFrag dig k a b) (dbits own σ) := by
  have hσk : σ k < 2 ^ (q + p) := hka ▸ hσ k hk
  have hσa : σ a < 2 ^ p := hla ▸ hσ a ha
  have hσb : σ b < 2 ^ q := hlb ▸ hσ b hb
  have hv : ArchytasZX.val E σ n = tB (2 ^ p) (2 ^ q) (σ k) (σ a) (σ b) := by
    unfold ArchytasZX.val
    rw [hkind, ho, hi]
    simp only [hd, ht, List.map_cons, List.map_nil]
  rw [hv]
  unfold fval val bFrag tB
  simp only [bsum, summand, List.append_nil, pn_nil, Int.cast_zero, zero_div, ex_zero, mul_one]
  rw [if_congr (b_cond own labs dig hown σ p q k a b hk ha hb hka hla hlb hσk hσa hσb) rfl rfl]
  simp [hσa, hσb]

theorem val_digits : ∀ (k v : ℕ), v < 2 ^ k →
    (v : ℤ) = ∑ a ∈ range k, (2 : ℤ) ^ a * (digit 2 a v : ℤ)
  | 0, v, hv => by simp at hv; simp [hv]
  | k + 1, v, hv => by
    rw [Finset.sum_range_succ']
    have ih := val_digits k (v / 2) (by rw [pow_succ] at hv; omega)
    have hs : ∀ a, digit 2 (a + 1) v = digit 2 a (v / 2) := by
      intro a; unfold digit; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    simp only [hs, pow_succ]
    have h0 : digit 2 0 v = v % 2 := by simp [digit]
    rw [h0]
    have : ∑ a ∈ range k, (2 : ℤ) ^ a * 2 * (digit 2 a (v / 2) : ℤ) =
        2 * ∑ a ∈ range k, (2 : ℤ) ^ a * (digit 2 a (v / 2) : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [this, ← ih]
    have := Nat.mod_add_div v 2
    simp only [pow_zero, one_mul]
    omega

/-- The terms `2^(a+b) x_a y_b / 2^k` with `a + b < k`, in units of `1 / M`. -/
def prodTerms (M K : ℕ) (xs ys : List ℕ) : Poly :=
  (List.range xs.length).flatMap fun a => (List.range (xs.length - a)).map fun b =>
    ([xs.getD a 0, ys.getD b 0], 2 ^ (a + b) * (M / K))

theorem pn_flatMap (τ : ℕ → ZMod 2) {α : Type} (f : α → Poly) :
    ∀ L : List α, pn τ (L.flatMap f) = (L.map fun x => pn τ (f x)).sum
  | [] => rfl
  | x :: L => by rw [List.flatMap_cons, pn_append, pn_flatMap τ f L]; simp

theorem list_sum_range {β : Type} [AddCommMonoid β] (f : ℕ → β) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]; simp

theorem pn_prodTerms (τ : ℕ → ZMod 2) (M K : ℕ) (xs ys : List ℕ) :
    pn τ (prodTerms M K xs ys) = ∑ a ∈ range xs.length, ∑ b ∈ range (xs.length - a),
      ((2 ^ (a + b) * (M / K) : ℕ) : ℤ) * (zq (τ (xs.getD a 0)) * zq (τ (ys.getD b 0))) := by
  unfold prodTerms
  rw [pn_flatMap, list_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← list_sum_range]
  simp only [pn, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro b _
  simp [mz, zq_mul]

theorem zq_digit (i v : ℕ) : zq ((digit 2 i v : ℕ) : ZMod 2) = (digit 2 i v : ℤ) := by
  have := digit_lt 2 i v (by norm_num)
  rcases bit_cases _ this with e | e <;> rw [e] <;> decide

/-- `ex (o j / 2^k)` as the terms of `prodTerms` at the digits of `o` and `j`. -/
theorem ex_prod_digits (M K q k : ℕ) (hK : K = 2 ^ k) (hq : M = K * q) (hM : 0 < M)
    (xs ys : List ℕ) (hx : xs.length = k) (hy : ys.length = k) (τ : ℕ → ZMod 2) (o j : ℕ)
    (ho : o < 2 ^ k) (hj : j < 2 ^ k)
    (hxo : ∀ a < k, τ (xs.getD a 0) = ((digit 2 a o : ℕ) : ZMod 2))
    (hyj : ∀ b < k, τ (ys.getD b 0) = ((digit 2 b j : ℕ) : ZMod 2)) :
    ex ((pn τ (prodTerms M K xs ys) : ℝ) / M) = ex (((o * j : ℕ) : ℝ) / K) := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hMK : M / K = q := by rw [hq, Nat.mul_div_cancel_left _ hK0]
  rw [pn_prodTerms, hx, hMK]
  set low : ℤ := ∑ a ∈ range k, ∑ b ∈ range (k - a),
    (2 : ℤ) ^ (a + b) * ((digit 2 a o : ℤ) * (digit 2 b j : ℤ)) with hlow
  have hpn : ∑ a ∈ range k, ∑ b ∈ range (k - a),
      ((2 ^ (a + b) * q : ℕ) : ℤ) * (zq (τ (xs.getD a 0)) * zq (τ (ys.getD b 0))) =
      q * low := by
    rw [hlow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a < k := Finset.mem_range.1 ha
    have hb' : b < k := by have := Finset.mem_range.1 hb; omega
    rw [hxo a ha', hyj b hb', zq_digit, zq_digit]
    push_cast
    ring
  rw [hpn]
  -- o j = low + K R
  obtain ⟨R, hR⟩ : ∃ R : ℤ, ((o * j : ℕ) : ℤ) = low + K * R := by
    have eo := val_digits k o ho
    have ej := val_digits k j hj
    refine ⟨∑ a ∈ range k, ∑ b ∈ Ico (k - a) k,
      (2 : ℤ) ^ (a + b - k) * ((digit 2 a o : ℤ) * (digit 2 b j : ℤ)), ?_⟩
    push_cast
    rw [eo, ej, Finset.sum_mul_sum, hlow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < k := Finset.mem_range.1 ha
    rw [← Finset.sum_range_add_sum_Ico _ (show k - a ≤ k by omega), Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_Ico.1 hb
      rw [hK]
      have : (2 : ℤ) ^ a * (digit 2 a o : ℤ) * ((2 : ℤ) ^ b * (digit 2 b j : ℤ)) =
          (2 : ℤ) ^ (a + b) * ((digit 2 a o : ℤ) * (digit 2 b j : ℤ)) := by ring
      rw [this, show a + b = k + (a + b - k) by omega, pow_add, Nat.add_sub_cancel_left]
      push_cast
      ring_nf
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK0.ne'
  have hq0 : (q : ℝ) ≠ 0 := by
    intro e
    have : (M : ℝ) = 0 := by rw [hq]; push_cast; rw [e, mul_zero]
    exact absurd this (by exact_mod_cast hM.ne')
  have e1 : ((q * low : ℤ) : ℝ) / M = (low : ℝ) / K := by
    rw [hq]; push_cast; field_simp
  have e2 : (((o * j : ℕ) : ℝ)) / K = (low : ℝ) / K + ((R : ℤ) : ℝ) := by
    have : (((o * j : ℕ) : ℝ)) = (((o * j : ℕ) : ℤ) : ℝ) := by push_cast; rfl
    rw [this, hR]
    push_cast
    field_simp
  rw [e1, e2, ex_int]


/-- F on `2^k`: the phase `o i / 2^k` over the digits, constant `sqrt 2 ^ (-k)`. -/
noncomputable def fFragD (M K k : ℕ) (dig : ℕ → List ℕ) (o i : ℕ) : Frag :=
  ⟨[], prodTerms M K (dig o) (dig i), [], (rt 2)⁻¹ ^ k⟩

theorem fFragD_c (M K k : ℕ) (dig : ℕ → List ℕ) (o i : ℕ) :
    (fFragD M K k dig o i).c = (rt 2)⁻¹ ^ k := rfl

theorem f_frag_dig (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hkind : n.kind = .F) (k : ℕ) (hd : E.dimv n.dim = 2 ^ k) (o i : ℕ)
    (ho : n.outs = [o]) (hi : n.ins = [i]) (hol : o ∈ labs) (hil : i ∈ labs)
    (hlo : (dig o).length = k) (hli : (dig i).length = k) (M K q : ℕ) (hK : K = 2 ^ k)
    (hq : M = K * q) (hM : 0 < M) :
    ArchytasZX.val E σ n = fval M (fFragD M K k dig o i) (dbits own σ) := by
  have hσo : σ o < 2 ^ k := hlo ▸ hσ o hol
  have hσi : σ i < 2 ^ k := hli ▸ hσ i hil
  have hv : ArchytasZX.val E σ n = fou (2 ^ k) (σ o) (σ i) := by
    unfold ArchytasZX.val
    rw [hkind, ho, hi]
    simp only [hd, List.map_cons, List.map_nil]
  rw [hv]
  unfold fval val fFragD
  simp only [bsum, summand, List.append_nil, List.not_mem_nil, IsEmpty.forall_iff,
    forall_const, if_true]
  rw [ex_prod_digits M K q k hK hq hM (dig o) (dig i) hlo hli _ (σ o) (σ i) hσo hσi
    (fun a ha => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlo]; exact ha),
        Option.getD_some, dbits_get hown σ hol])
    (fun b hb => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hli]; exact hb),
        Option.getD_some, dbits_get hown σ hil])]
  unfold fou
  rw [om_eq_ex, hK]
  have hr : ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) = rt 2 ^ k := by
    rw [← ArchytasZX.Sym.rt_pow]
  rw [hr, div_eq_mul_inv, inv_pow, mul_comm]


theorem ex_conj (θ : ℝ) : (starRingEnd ℂ) (ex θ) = ex (-θ) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem ex_neg_of (a b : ℝ) (h : ex a = ex b) : ex (-a) = ex (-b) := by
  have ha : ex (-a) * ex a = 1 := by rw [← ex_add]; simp [ex_zero]
  have hb : ex (-b) * ex b = 1 := by rw [← ex_add]; simp [ex_zero]
  have hne : ex b ≠ 0 := Complex.exp_ne_zero _
  rw [h] at ha
  exact mul_right_cancel₀ hne (ha.trans hb.symm)

/-- X on `2^k` with the fresh digit variables `ys`: the phase table `P` over `ys`, `y o / 2^k`
per output and `-y i / 2^k` per input over the digits, constant `sqrt 2 ^ (-k legs)`. -/
noncomputable def xFragD (M K k : ℕ) (dig : ℕ → List ℕ) (P : Poly) (ys os is : List ℕ) : Frag :=
  ⟨ys, P ++ (os.flatMap fun o => prodTerms M K (dig o) ys) ++
    (is.flatMap fun i => negP M (prodTerms M K (dig i) ys)), [],
    (rt 2)⁻¹ ^ (k * (os.length + is.length))⟩

theorem xFragD_c (M K k : ℕ) (dig : ℕ → List ℕ) (P : Poly) (ys os is : List ℕ) :
    (xFragD M K k dig P ys os is).c = (rt 2)⁻¹ ^ (k * (os.length + is.length)) := rfl

/-- One term of the X spider's sum on `2^k` as its fragment's summand at the digits of `j` on
`ys`. -/
theorem x_term_dig (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (φ : ℕ → ℝ) (os is : List ℕ) (k : ℕ)
    (hlabs : ∀ l ∈ os ++ is, l ∈ labs) (hlen : lensOK dig k (os ++ is) = true)
    (ys : List ℕ) (hys : ys.length = k) (hnd : ys.Nodup)
    (hfresh : ys.all (fun y => (List.lookup y own).isNone) = true)
    (M q : ℕ) (hq : M = 2 ^ k * q) (hM : 0 < M) (P : Poly) (hφ : PhOK M ys P φ)
    (hPv : P.all (fun t => t.1.all fun x => decide (x ∈ ys)) = true) (j : ℕ) (hj' : j < 2 ^ k) :
    ex (φ j) * ((os.map σ).map fun o => fou (2 ^ k) o j).prod *
        ((is.map σ).map fun i => (starRingEnd ℂ) (fou (2 ^ k) i j)).prod =
      summand M ((rt 2)⁻¹ ^ (k * (os.length + is.length)))
        ⟨ys, P ++ (os.flatMap fun o => prodTerms M (2 ^ k) (dig o) ys) ++
          (is.flatMap fun i => negP M (prodTerms M (2 ^ k) (dig i) ys)), [], []⟩
        (setBits ys j (dbits own σ)) := by
  have hrt : ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) = rt 2 ^ k := by
    rw [← ArchytasZX.Sym.rt_pow]
  have hlen' : ∀ l ∈ os ++ is, (dig l).length = k := by
    intro l hl
    simpa [lensOK] using (List.all_eq_true.1 hlen) l hl
  have hσk : ∀ l ∈ os ++ is, σ l < 2 ^ k := fun l hl =>
    (hlen' l hl) ▸ hσ l (hlabs l hl)
  have hnone : ∀ y ∈ ys, List.lookup y own = none := by
    intro y hy
    simpa using (List.all_eq_true.1 hfresh) y hy
  have hdisj : ∀ l ∈ os ++ is, ∀ x ∈ dig l, x ∉ ys := by
    intro l hl x hx hxy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := ownOK_get hown (hlabs l hl) hi
    rw [hnone _ hxy] at this
    exact absurd this (by simp)
  set τ := setBits ys j (dbits own σ) with hτ
  -- digits under τ
  have hleg : ∀ l ∈ os ++ is, ∀ a < k, τ ((dig l).getD a 0) = ((digit 2 a (σ l) : ℕ) : ZMod 2) := by
    intro l hl a ha
    have hal : a < (dig l).length := by rw [hlen' l hl]; exact ha
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hal, Option.getD_some, hτ,
      setBits_not _ _ _ _ (hdisj l hl _ (List.getElem_mem hal)), dbits_get hown σ (hlabs l hl)]
  have hyj : ∀ b < k, τ (ys.getD b 0) = ((digit 2 b j : ℕ) : ZMod 2) := by
    intro b hb
    have hbl : b < ys.length := by rw [hys]; exact hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl, Option.getD_some, hτ]
    have := setBits_idx ys j (dbits own σ) hnd b hbl
    simpa using this
  have hG : ∀ o ∈ os, fou (2 ^ k) (σ o) j =
      (rt 2)⁻¹ ^ k * ex ((pn τ (prodTerms M (2 ^ k) (dig o) ys) : ℝ) / M) := by
    intro o ho
    have hol : o ∈ os ++ is := List.mem_append_left _ ho
    rw [ex_prod_digits M _ q k rfl hq hM (dig o) ys (hlen' o hol) hys τ (σ o) j (hσk o hol) hj'
      (hleg o hol) hyj]
    unfold fou
    rw [om_eq_ex, hrt, div_eq_mul_inv, inv_pow, mul_comm]
  have hG' : ∀ i ∈ is, (starRingEnd ℂ) (fou (2 ^ k) (σ i) j) =
      (rt 2)⁻¹ ^ k * ex ((pn τ (negP M (prodTerms M (2 ^ k) (dig i) ys)) : ℝ) / M) := by
    intro i hi
    have hil : i ∈ os ++ is := List.mem_append_right _ hi
    have e := ex_prod_digits M _ q k rfl hq hM (dig i) ys (hlen' i hil) hys τ (σ i) j
      (hσk i hil) hj' (hleg i hil) hyj
    have en : ex ((pn τ (negP M (prodTerms M (2 ^ k) (dig i) ys)) : ℝ) / M) =
        ex (-((pn τ (prodTerms M (2 ^ k) (dig i) ys) : ℝ) / M)) := by
      rw [ex_peq hM (pn_negP τ M hM _)]
      push_cast
      ring_nf
    rw [en, ex_neg_of _ _ e]
    unfold fou
    rw [om_eq_ex, map_div₀, ex_conj, Complex.conj_ofReal, hrt, div_eq_mul_inv, inv_pow, mul_comm]
  -- the summand
  simp only [summand, List.append_nil, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
    if_true, pn_append, pn_flatMap]
  have hPj : ex ((pn τ P : ℝ) / M) = ex (φ j) := by
    have hpn : pn τ P = pn (setBits ys j fun _ => 0) P := by
      apply pn_congr
      intro t ht x hx
      have hxy : x ∈ ys := by
        have := List.all_eq_true.1 hPv t ht
        simpa using List.all_eq_true.1 this x hx
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hxy
      rw [hτ, show ys[b] = ys.get ⟨b, hb⟩ from rfl, setBits_idx ys j _ hnd b hb,
        setBits_idx ys j _ hnd b hb]
    rw [hpn]
    exact hφ j (by rw [hys]; exact hj')
  have hO : ((os.map σ).map fun o => fou (2 ^ k) o j).prod =
      ((rt 2)⁻¹ ^ k) ^ os.length *
        ex ((((os.map fun o => pn τ (prodTerms M (2 ^ k) (dig o) ys)).sum : ℤ) : ℝ) / M) := by
    rw [List.map_map, ← prod_ex]
    congr 1
    apply List.map_congr_left
    intro o ho
    simpa using hG o ho
  have hI : ((is.map σ).map fun i => (starRingEnd ℂ) (fou (2 ^ k) i j)).prod =
      ((rt 2)⁻¹ ^ k) ^ is.length *
        ex ((((is.map fun i => pn τ (negP M (prodTerms M (2 ^ k) (dig i) ys))).sum : ℤ) : ℝ) /
          M) := by
    rw [List.map_map, ← prod_ex]
    congr 1
    apply List.map_congr_left
    intro i hi
    simpa using hG' i hi
  rw [hO, hI]
  push_cast
  rw [add_div, add_div, ex_add, ex_add, hPj]
  ring

theorem x_frag_digP (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hkind : n.kind = .X) (k : ℕ) (hd : E.dimv n.dim = 2 ^ k)
    (hlabs : ∀ l ∈ n.outs ++ n.ins, l ∈ labs) (hlen : lensOK dig k (n.outs ++ n.ins) = true)
    (ys : List ℕ) (hys : ys.length = k) (hnd : ys.Nodup)
    (hfresh : ys.all (fun y => (List.lookup y own).isNone) = true)
    (M K q : ℕ) (hK : K = 2 ^ k) (hq : M = K * q) (hM : 0 < M) (P : Poly)
    (hφ : PhOK M ys P (E.phase n.ph))
    (hPv : P.all (fun t => t.1.all fun x => decide (x ∈ ys)) = true) :
    ArchytasZX.val E σ n = fval M (xFragD M K k dig P ys n.outs n.ins) (dbits own σ) := by
  subst hK
  have hv : ArchytasZX.val E σ n = tX (2 ^ k) (E.phase n.ph) (n.outs.map σ) (n.ins.map σ) := by
    unfold ArchytasZX.val
    rw [hkind]
    simp only [hd]
  rw [hv]
  unfold fval val xFragD
  dsimp only
  rw [← sum_setBits _ ys (dbits own σ), hys]
  unfold tX
  exact Finset.sum_congr rfl fun j hj => x_term_dig σ own labs dig hown hσ _ n.outs n.ins k hlabs
    hlen ys hys hnd hfresh M q hq hM P hφ hPv j (Finset.mem_range.1 hj)

theorem x_frag_dig (E : Env) (σ : ℕ → ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (hown : ownOK own labs dig = true) (hσ : ∀ l ∈ labs, σ l < 2 ^ (dig l).length)
    (n : Node) (hkind : n.kind = .X) (k : ℕ) (hd : E.dimv n.dim = 2 ^ k)
    (hlabs : ∀ l ∈ n.outs ++ n.ins, l ∈ labs) (hlen : lensOK dig k (n.outs ++ n.ins) = true)
    (ys : List ℕ) (hys : ys.length = k) (hnd : ys.Nodup)
    (hfresh : ys.all (fun y => (List.lookup y own).isNone) = true)
    (M K q : ℕ) (hK : K = 2 ^ k) (hq : M = K * q) (hM : 0 < M) (P : Poly) (ts : List ℕ)
    (hph : ∀ v, E.phase n.ph v = ((ts.getD v 0 : ℕ) : ℝ) / M)
    (htab : tableOK M ys P ts = true)
    (hPv : P.all (fun t => t.1.all fun x => decide (x ∈ ys)) = true) :
    ArchytasZX.val E σ n = fval M (xFragD M K k dig P ys n.outs n.ins) (dbits own σ) :=
  x_frag_digP E σ own labs dig hown hσ n hkind k hd hlabs hlen ys hys hnd hfresh M K q hK hq hM P
    (phOK_of_table M hM ys P ts _ hph htab) hPv

/-! ## Networks over digit variables -/

/-- The network's path sum over digits: the summed labels' digits then the fragments' paths. -/
def netDataD (dig : ℕ → List ℕ) (N : Net) (fs : List Frag) : Data :=
  ⟨N.int.flatMap dig ++ (joinAll fs).path, (joinAll fs).phase, (joinAll fs).cons, []⟩

/-- `NetPS` over digit variables: the owner table, each node's entry as its fragment's value at
the digits of in-range label values, disjoint fragment paths, every label of dimension
`2 ^ |dig l|`, and every label summed or on the boundary. -/
structure NetPSD (E : Env) (N : Net) (M : ℕ) (own : Own) (labs : List ℕ) (dig : ℕ → List ℕ)
    (ps : List (Node × Frag)) : Prop where
  ownok : ownOK own labs dig = true
  nodes : N.nodes = ps.map Prod.fst
  node : ∀ p ∈ ps, ∀ σ, (∀ l ∈ labs, σ l < 2 ^ (dig l).length) →
    ArchytasZX.val E σ p.1 = fval M p.2 (dbits own σ)
  disj : (ps.map Prod.snd).Pairwise fun a b => Disj a b ∧ Disj b a
  dims : ∀ l ∈ labs, labDim E l = 2 ^ (dig l).length
  cover : ∀ l ∈ labelsOf N.nodes, l ∈ N.int ∨ l ∈ N.bnd
  sub : ∀ l ∈ N.int ++ N.bnd, l ∈ labs

theorem NetPSD.eval_eq {E : Env} {N : Net} {M : ℕ} {own : Own} {labs : List ℕ}
    {dig : ℕ → List ℕ} {ps : List (Node × Frag)} (h : NetPSD E N M own labs dig ps)
    (σ : ℕ → ℕ) (hσ : InRange E N.bnd σ) :
    eval E N σ = val M (joinAll (ps.map Prod.snd)).c (netDataD dig N (ps.map Prod.snd))
      (dbits own (clamp N.bnd σ)) := by
  have he : eval E N σ = eval E N (clamp N.bnd σ) := by
    unfold eval
    apply sumOver_ext (labDim E) N.int (labelsOf N.nodes) _ (prodVal_reads E N.nodes)
    intro x hx hn
    rcases h.cover x hx with hi | hb
    · exact absurd hi hn
    · simp [clamp, hb]
  rw [he]
  unfold eval
  have hint : ∀ l ∈ N.int, l ∈ labs := fun l hl => h.sub l (List.mem_append_left _ hl)
  set F := joinAll (ps.map Prod.snd) with hF
  have hcongr : sumOver (labDim E) N.int (prodVal E N.nodes) (clamp N.bnd σ) =
      sumOver (labDim E) N.int (fun σ' => fval M F (dbits own σ')) (clamp N.bnd σ) := by
    apply sumOver_congr
    intro τ hτ hr
    have hrange : ∀ l ∈ labs, τ l < 2 ^ (dig l).length := by
      intro l hl
      by_cases hli : l ∈ N.int
      · have := hr l hli
        rwa [h.dims l hl] at this
      · rw [hτ l hli]
        unfold clamp
        split_ifs with hlb
        · have := hσ l hlb
          rwa [h.dims l hl] at this
        · positivity
    rw [hF, fval_joinAll M _ _ h.disj, prodVal, h.nodes, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact h.node p hp τ hrange
  rw [hcongr, sumOver_dbits (labDim E) h.ownok (fval M F) N.int hint
    (fun l hl => h.dims l (hint l hl))]
  unfold fval val netDataD
  rw [bsum_append]
  rfl

/-- Two networks with one boundary whose digit path sums, scaled by `s₁` and `s₂`, agree at
every Boolean assignment. -/
theorem equal_psd {E : Env} {N₁ N₂ : Net} {M : ℕ} {own : Own} {labs : List ℕ}
    {dig : ℕ → List ℕ} {ps₁ ps₂ : List (Node × Frag)} (s₁ s₂ : ℂ)
    (h₁ : NetPSD E N₁ M own labs dig ps₁) (h₂ : NetPSD E N₂ M own labs dig ps₂)
    (hb : N₁.bnd = N₂.bnd)
    (hv : ∀ τ, s₁ * val M (joinAll (ps₁.map Prod.snd)).c (netDataD dig N₁ (ps₁.map Prod.snd)) τ =
      s₂ * val M (joinAll (ps₂.map Prod.snd)).c (netDataD dig N₂ (ps₂.map Prod.snd)) τ) :
    Equal E s₁ N₁ s₂ N₂ := by
  refine ⟨hb ▸ List.Perm.refl _, fun σ hσ => ?_⟩
  have hσ₂ : InRange E N₂.bnd σ := hb ▸ hσ
  rw [h₁.eval_eq σ hσ, h₂.eval_eq σ hσ₂, ← hb]
  exact hv _


/-- Whether every variable of the phase, constraints and rows of `s` is in `vs`. -/
def varsIn (vs : List ℕ) (s : Data) : Bool :=
  (pvars s.phase ++ fvars (s.cons ++ s.rows)).all fun x => decide (x ∈ vs)

theorem mz_agree (τ τ' : ℕ → ZMod 2) (m : Mono) (h : ∀ x ∈ m, τ x = τ' x) : mz τ m = mz τ' m := by
  unfold mz
  congr 1
  exact List.map_congr_left h

theorem fz_agree (τ τ' : ℕ → ZMod 2) (q : F2) (h : ∀ m ∈ q, ∀ x ∈ m, τ x = τ' x) :
    fz τ q = fz τ' q := by
  unfold fz
  congr 1
  exact List.map_congr_left fun m hm => mz_agree τ τ' m (h m hm)

/-- A path-free sum over variables in `vs`, at two assignments agreeing on `vs`. -/
theorem val_agree (M : ℕ) (c : ℂ) (s : Data) (vs : List ℕ) (τ τ' : ℕ → ZMod 2)
    (hp : s.path = []) (hv : varsIn vs s = true) (h : ∀ x ∈ vs, τ x = τ' x) :
    val M c s τ = val M c s τ' := by
  unfold val
  rw [hp]
  simp only [bsum]
  have hall := List.all_eq_true.1 hv
  have hx : ∀ x ∈ pvars s.phase ++ fvars (s.cons ++ s.rows), τ x = τ' x := fun x hx =>
    h x (by simpa using hall x hx)
  unfold summand
  have hpn : pn τ s.phase = pn τ' s.phase := by
    apply pn_congr
    intro t ht x hxt
    exact hx x (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hxt⟩))
  have hcond : (∀ q ∈ s.cons ++ s.rows, fz τ q = 0) ↔ (∀ q ∈ s.cons ++ s.rows, fz τ' q = 0) := by
    have hq : ∀ q ∈ s.cons ++ s.rows, fz τ q = fz τ' q := fun q hq =>
      fz_agree τ τ' q fun m hm x hxm => hx x (List.mem_append_right _
        (List.mem_flatMap.2 ⟨q, hq, List.mem_flatMap.2 ⟨m, hm, hxm⟩⟩))
    exact ⟨fun H q h' => (hq q h') ▸ H q h', fun H q h' => (hq q h').symm ▸ H q h'⟩
  rw [hpn, if_congr hcond rfl rfl]

theorem dbits_agree (own₁ own₂ : Own) (σ : ℕ → ℕ) (vs : List ℕ)
    (h : vs.all (fun x => decide (List.lookup x own₁ = List.lookup x own₂)) = true) :
    ∀ x ∈ vs, dbits own₁ σ x = dbits own₂ σ x := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simp only [decide_eq_true_eq] at this
  unfold dbits
  rw [this]

/-- `equal_psd` with an owner table, labels and digits per side. -/
theorem equal_psd2 {E : Env} {N₁ N₂ : Net} {M : ℕ} {own₁ own₂ : Own} {labs₁ labs₂ : List ℕ}
    {dig₁ dig₂ : ℕ → List ℕ} {ps₁ ps₂ : List (Node × Frag)} (s₁ s₂ : ℂ)
    (h₁ : NetPSD E N₁ M own₁ labs₁ dig₁ ps₁) (h₂ : NetPSD E N₂ M own₂ labs₂ dig₂ ps₂)
    (hb : N₁.bnd = N₂.bnd)
    (hv : ∀ σ, s₁ * val M (joinAll (ps₁.map Prod.snd)).c (netDataD dig₁ N₁ (ps₁.map Prod.snd))
        (dbits own₁ (clamp N₁.bnd σ)) =
      s₂ * val M (joinAll (ps₂.map Prod.snd)).c (netDataD dig₂ N₂ (ps₂.map Prod.snd))
        (dbits own₂ (clamp N₂.bnd σ))) :
    Equal E s₁ N₁ s₂ N₂ := by
  refine ⟨hb ▸ List.Perm.refl _, fun σ hσ => ?_⟩
  have hσ₂ : InRange E N₂.bnd σ := hb ▸ hσ
  rw [h₁.eval_eq σ hσ, h₂.eval_eq σ hσ₂]
  exact hv σ

end PSem
end ArchytasZX
