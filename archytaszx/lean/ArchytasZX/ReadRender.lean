/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadFast
import Mathlib.Data.Nat.Log

/-!
# A read text by writing the diagram out

Instead of reading a long text character by character, the diagram is written out line by line as
numbers in base 256 and compared with the text's pieces, each packed to one number. `text_ok`
proves that `read` gives the written diagram.
-/

namespace ArchytasZX.Read

open DBridge KRec

/-! ## Bytes -/

/-- The `m` bytes of `v`, the highest first. -/
def unp : ℕ → ℕ → List Char
  | 0, _ => []
  | m + 1, v => Char.ofNat (v / 256 ^ m % 256) :: unp m v

theorem unp_length : ∀ m v, (unp m v).length = m
  | 0, _ => rfl
  | m + 1, v => by simp [unp, unp_length m v]

theorem unp_mod : ∀ m k v, m ≤ k → unp m (v % 256 ^ k) = unp m v
  | 0, _, _, _ => rfl
  | m + 1, k, v, h => by
    simp only [unp]
    rw [unp_mod m k v (by omega)]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by omega⟩
    have h1 : 256 ^ (m + 1 + j) = 256 ^ m * (256 * 256 ^ j) := by ring
    rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem unp_add : ∀ a b x y, y < 256 ^ b → unp (a + b) (x * 256 ^ b + y) = unp a x ++ unp b y
  | 0, b, x, y, h => by
    rw [Nat.zero_add, ← unp_mod b b _ le_rfl, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]
    rfl
  | a + 1, b, x, y, h => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [unp, List.cons_append]
    rw [unp_add a b x y h]
    congr 3
    rw [show 256 ^ (a + b) = 256 ^ b * 256 ^ a by ring, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm x, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, Nat.add_zero]

/-- A run of characters: how many, and the number they write. -/
abbrev Seg := ℕ × ℕ

def Seg.ok (s : Seg) : Prop := s.2 < 256 ^ s.1

def segC (s : List Seg) : List Char := s.flatMap fun x => unp x.1 x.2

/-- The segments after the number `a`. -/
def packS : List Seg → ℕ → ℕ
  | [], a => a
  | s :: t, a => packS t (a * 256 ^ s.1 + s.2)

theorem packS_spec : ∀ (s : List Seg), (∀ x ∈ s, x.ok) → ∃ m v, v < 256 ^ m ∧ unp m v = segC s ∧
    ∀ a, packS s a = a * 256 ^ m + v
  | [], _ => ⟨0, 0, by simp, rfl, fun a => by simp [packS]⟩
  | x :: s, h => by
    obtain ⟨m, v, h1, h2, h3⟩ := packS_spec s fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx : x.2 < 256 ^ x.1 := h x List.mem_cons_self
    refine ⟨x.1 + m, x.2 * 256 ^ m + v, ?_, ?_, fun a => ?_⟩
    · calc x.2 * 256 ^ m + v < x.2 * 256 ^ m + 256 ^ m := by omega
        _ = (x.2 + 1) * 256 ^ m := by ring
        _ ≤ 256 ^ x.1 * 256 ^ m := Nat.mul_le_mul_right _ hx
        _ = 256 ^ (x.1 + m) := by ring
    · rw [unp_add _ _ _ _ h1, h2]; rfl
    · rw [packS, h3]; ring

/-- The characters after the number `a` make the number `N`. -/
noncomputable def goC (l : List Char) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a N => Nat.beq a N)
    (fun c _ ih a N => andK (Nat.blt c.toNat 256) (ih (Nat.add (Nat.mul a 256) c.toNat) N)) l

theorem goC_ok : ∀ (l : List Char) (a N : ℕ), goC l a N = true →
    ∃ s : List Seg, (∀ x ∈ s, x.ok) ∧ segC s = l ∧ packS s a = N
  | [], a, N, h => ⟨[], by simp, rfl, Nat.eq_of_beq_eq_true h⟩
  | c :: l, a, N, h => by
    have h' : andK _ (goC l _ N) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨s, h1, h2, h3⟩ := goC_ok l _ N h'.2
    refine ⟨(1, c.toNat) :: s, ?_, ?_, h3⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa [Seg.ok] using h'.1
      · exact h1 x hx
    · rw [← h2]
      simp [segC, unp, Nat.mod_eq_of_lt h'.1, Char.ofNat_toNat]

/-- Characters and segments that make one number from `1` are the same characters. -/
theorem goC_eq {l : List Char} {s : List Seg} (hs : ∀ x ∈ s, x.ok) {N : ℕ} (h : goC l 1 N = true)
    (h' : packS s 1 = N) : l = segC s := by
  obtain ⟨t, h1, h2, h3⟩ := goC_ok l 1 N h
  obtain ⟨m, v, a1, a2, a3⟩ := packS_spec s hs
  obtain ⟨k, w, b1, b2, b3⟩ := packS_spec t h1
  rw [a3] at h'
  rw [b3, ← h'] at h3
  have hmk : k = m := by
    rcases Nat.lt_trichotomy k m with h | h | h
    · have := Nat.pow_le_pow_right (n := 256) (by omega) (Nat.succ_le_of_lt h)
      have e : 256 ^ k.succ = 256 * 256 ^ k := by rw [pow_succ]; ring
      omega
    · exact h
    · have := Nat.pow_le_pow_right (n := 256) (by omega) (Nat.succ_le_of_lt h)
      have e : 256 ^ m.succ = 256 * 256 ^ m := by rw [pow_succ]; ring
      omega
  subst hmk
  have : w = v := by omega
  subst this
  rw [← h2, ← b2, a2]

/-! ## Words -/

def alnum (a : ℕ) : Bool := digit? a || letter? a

theorem alnum_pos {a : ℕ} (h : alnum a = true) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | h'
  · exact absurd h (by decide)
  · exact h'

/-- A character that ends a word. -/
def brk (l : List Char) : Prop := ∀ a t, l = a :: t → alnum a.toNat = false

theorem lex_brk {l : List Char} (h : brk l) (c s n : ℕ) :
    lex l c s n = endw c s n (lex l 0 0 0) := by
  cases l with
  | nil => rfl
  | cons a t =>
    have := h a t rfl
    simp only [alnum, Bool.or_eq_false_iff] at this
    simp only [lex, this.1, this.2, Bool.false_eq_true, ite_false]
    rfl

/-- `lex` splits after a character that ends a word. -/
theorem lex_snoc : ∀ (l : List Char) (a : Char) (r : List Char) (c s n : ℕ), alnum a.toNat = false →
    lex (l ++ a :: r) c s n = lex (l ++ [a]) c s n ++ lex r 0 0 0
  | [], a, r, c, s, n, h => by
    simp only [alnum, Bool.or_eq_false_iff] at h
    simp only [List.nil_append, lex, h.1, h.2, Bool.false_eq_true, ite_false, endw]
    have e : Nat.beq 0 0 = true := rfl
    cases Nat.beq c 0 <;> cases Nat.beq a.toNat 32 <;> simp [e]
  | b :: l, a, r, c, s, n, h => by
    have ih := lex_snoc l a r
    simp only [List.cons_append, lex]
    split_ifs
    · exact ih _ _ _ h
    · exact ih _ _ _ h
    all_goals (simp only [endw]; split_ifs <;> simp [ih _ _ _ h])

/-- A text that ends in a character that ends a word. -/
def Ends (l : List Char) : Prop := ∃ m a, l = m ++ [a] ∧ alnum a.toNat = false

theorem lex_app {l : List Char} (h : Ends l) (r : List Char) :
    lex (l ++ r) 0 0 0 = lex l 0 0 0 ++ lex r 0 0 0 := by
  obtain ⟨m, a, rfl, ha⟩ := h
  rw [List.append_assoc, List.singleton_append]
  exact lex_snoc m a r 0 0 0 ha

theorem code_app (a b : List Char) (c : ℕ) :
    (a ++ b).foldl (fun c x => c * 256 + x.toNat) c =
      b.foldl (fun c x => c * 256 + x.toNat) (a.foldl (fun c x => c * 256 + x.toNat) c) :=
  List.foldl_append

/-- A word before a text that ends it is one word. -/
theorem lex_word : ∀ (w : List Char) (c s n : ℕ), (∀ a ∈ w, alnum a.toNat = true) →
    0 < c ∨ w ≠ [] → ∃ s' n', ∀ r, brk r → lex (w ++ r) c s n =
      .w (w.foldl (fun c x => c * 256 + x.toNat) c) s' n' :: lex r 0 0 0
  | [], c, s, n, _, h => by
    refine ⟨s, n, fun r hr => ?_⟩
    have hc : 0 < c := h.resolve_right (by simp)
    have e : Nat.beq c 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    rw [List.nil_append, lex_brk hr, endw, e]
    rfl
  | a :: w, c, s, n, hw, _ => by
    have ha := hw a List.mem_cons_self
    have hp := alnum_pos ha
    have hw' : ∀ b ∈ w, alnum b.toNat = true := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    simp only [alnum, Bool.or_eq_true] at ha
    simp only [List.cons_append, lex, List.foldl_cons]
    by_cases h1 : digit? a.toNat = true
    · simp only [h1, ite_true]
      exact lex_word w _ _ _ hw' (.inl (by omega))
    · simp only [h1, ha.resolve_left h1, ite_true]
      exact lex_word w _ _ _ hw' (.inl (by omega))

/-- The number `v` writes `m` letters and digits. -/
def isWord (m v : ℕ) : Prop := 0 < m ∧ v < 256 ^ m ∧ ∀ a ∈ unp m v, alnum a.toNat = true

theorem code_unp : ∀ (m v c : ℕ), v < 256 ^ m →
    (unp m v).foldl (fun c x => c * 256 + x.toNat) c = c * 256 ^ m + v
  | 0, v, c, h => by simp at h; simp [unp, h]
  | m + 1, v, c, h => by
    have hq : v / 256 ^ m < 256 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at h; omega)
    have hc : (Char.ofNat (v / 256 ^ m % 256)).toNat = v / 256 ^ m := by
      rw [Nat.mod_eq_of_lt hq]
      have : (v / 256 ^ m).isValidChar := .inl (by omega)
      simp [Char.ofNat, this, Char.toNat, Char.ofNatAux]
    rw [unp, List.foldl_cons, hc, ← unp_mod m m v le_rfl, code_unp m _ _ (Nat.mod_lt _ (by positivity))]
    have := Nat.div_add_mod v (256 ^ m)
    rw [pow_succ]
    nlinarith

theorem lex_isWord {m v : ℕ} (h : isWord m v) :
    ∃ s n, ∀ r, brk r → lex (unp m v ++ r) 0 0 0 = .w v s n :: lex r 0 0 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : unp m v ≠ [] := by
    intro e; have := unp_length m v; rw [e] at this; simp at this; omega
  obtain ⟨s, n, e⟩ := lex_word (unp m v) 0 0 0 h3 (.inr hne)
  simp only [code_unp m v 0 h2, Nat.zero_mul, Nat.zero_add] at e
  exact ⟨s, n, e⟩

/-- The `m` bytes of `v` are letters and digits. -/
noncomputable def alK (m v : ℕ) : Bool :=
  Nat.rec true (fun i ih => andK (alnum (Nat.mod (Nat.div v (Nat.pow 256 i)) 256)) ih) m

theorem alK_ok : ∀ m v, alK m v = true → ∀ a ∈ unp m v, alnum a.toNat = true
  | 0, _, _ => by simp [unp]
  | m + 1, v, h => by
    have h' : andK (alnum (v / 256 ^ m % 256)) (alK m v) = true := h
    simp only [andK_eq, Bool.and_eq_true] at h'
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · have : (v / 256 ^ m % 256).isValidChar := .inl (by
        have := Nat.mod_lt (v / 256 ^ m) (show 0 < 256 by omega); omega)
      simpa [Char.ofNat, this, Char.toNat, Char.ofNatAux] using h'.1
    · exact alK_ok m v h'.2 a ha

/-- A word has one length. -/
theorem isWord_len {m k v : ℕ} (h : isWord m v) (h1 : 256 ^ (k - 1) ≤ v) (h2 : v < 256 ^ k) :
    isWord k v := by
  obtain ⟨a, b, c⟩ := h
  have hv : 256 ^ (m - 1) ≤ v := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := alnum_pos (c _ List.mem_cons_self)
    have hq : v / 256 ^ j < 256 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at b; omega)
    have hval : (v / 256 ^ j % 256).isValidChar := .inl (by omega)
    rw [show (Char.ofNat (v / 256 ^ j % 256)).toNat = v / 256 ^ j % 256 by
      simp [Char.ofNat, hval, Char.toNat, Char.ofNatAux], Nat.mod_eq_of_lt hq] at this
    exact (Nat.div_pos_iff.1 this).2
  have : k = m := by
    rcases Nat.lt_trichotomy k m with h | h | h
    · have := Nat.pow_le_pow_right (n := 256) (by omega) (show k ≤ m - 1 by omega); omega
    · exact h
    · have := Nat.pow_le_pow_right (n := 256) (by omega) (show m ≤ k - 1 by omega); omega
  exact this ▸ ⟨a, b, c⟩

/-! ## Lines -/

theorem lines_app : ∀ (x y : List Tok), lines (x ++ .p 10 :: y) = lines x ++ lines y
  | [], y => rfl
  | a :: x, y => by
    have ih := lines_app x y
    have hne : ∀ z, lines z ≠ [] := fun z => by
      cases z with
      | nil => simp [lines]
      | cons b z =>
        unfold lines
        split <;> first | (simp; done) | (generalize lines _ = q; cases q <;> simp)
    by_cases h : a = .p 10
    · subst h; simp [lines, ih]
    · have e : ∀ z, lines (a :: z) = match lines z with
          | [] => [[a]]
          | l :: ls => (a :: l) :: ls := fun z => by
        cases a with
        | w c s n => rfl
        | p c =>
          have hc : c ≠ 10 := fun e => h (e ▸ rfl)
          rw [lines.eq_def]
          split
          · next h => exact absurd h (by simp)
          · next h => simp only [List.cons.injEq, Tok.p.injEq] at h; exact absurd h.1 hc
          · next h =>
            simp only [List.cons.injEq] at h
            rw [h.1, h.2]
            generalize lines _ = q
            cases q <;> rfl
      rw [List.cons_append, e, e, ih]
      cases hx : lines x with
      | nil => exact absurd hx (hne x)
      | cons l ls => rfl

theorem lines_one : ∀ (x : List Tok), .p 10 ∉ x → lines x = [x]
  | [], _ => rfl
  | a :: x, h => by
    have ih := lines_one x fun h' => h (List.mem_cons_of_mem _ h')
    have ha : a ≠ .p 10 := fun e => h (e ▸ List.mem_cons_self)
    cases a with
    | w c s n => simp [lines, ih]
    | p c =>
      have hc : c ≠ 10 := fun e => ha (e ▸ rfl)
      rw [lines.eq_def]
      split
      · next h => exact absurd h (by simp)
      · next h => simp only [List.cons.injEq, Tok.p.injEq] at h; exact absurd h.1 hc
      · next h => simp only [List.cons.injEq] at h; rw [← h.1, ← h.2, ih]

theorem app_assoc (a b c : Src) : (a.app b).app c = a.app (b.app c) := by
  simp [Src.app, List.append_assoc]

theorem app_nil (a : Src) : a.app {} = a := by simp [Src.app]

theorem nil_app (a : Src) : Src.app {} a = a := by simp [Src.app]

theorem block_app (ps : List (ℕ × ℕ)) : ∀ (x y : List (List Tok)) (a b : Src),
    block ps x = some a → block ps y = some b → block ps (x ++ y) = some (a.app b)
  | [], y, a, b, h, h' => by
    simp only [block, Option.some.injEq] at h; subst h; rw [List.nil_append, h', nil_app]
  | l :: x, y, a, b, h, h' => by
    simp only [block, List.cons_append] at h ⊢
    cases hl : line ps l with
    | none => simp [hl] at h
    | some u =>
      cases hx : block ps x with
      | none => simp [hl, hx] at h
      | some v =>
        simp only [hl, hx, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        rw [block_app ps x y v b hx h']
        simp [app_assoc]

theorem params_app (x y : List (List Tok)) :
    (x ++ y).flatMap param = x.flatMap param ++ y.flatMap param := List.flatMap_append

theorem gaps_app : ∀ (l r : List Char) (s : ℕ), gaps (l ++ r) s = (gaps l s).bind (gaps r)
  | [], _, _ => rfl
  | a :: l, r, s => by
    simp only [List.cons_append, gaps, gaps_app l r]
    split_ifs <;> rfl

/-- A word leaves no blank or mark behind it. -/
theorem gaps_word : ∀ (w : List Char) (s : ℕ), (∀ a ∈ w, alnum a.toNat = true) → w ≠ [] →
    gaps w s = some 0
  | [], _, _, h => absurd rfl h
  | a :: w, s, h, _ => by
    have ha := h a List.mem_cons_self
    have h1 : a.toNat ≠ 32 := fun e => by rw [e] at ha; exact absurd ha (by decide)
    have h2 : a.toNat ≠ 46 := fun e => by rw [e] at ha; exact absurd ha (by decide)
    have h3 : a.toNat ≠ 45 := fun e => by rw [e] at ha; exact absurd ha (by decide)
    have h4 : a.toNat ≠ 62 := fun e => by rw [e] at ha; exact absurd ha (by decide)
    simp only [gaps, h1, h2, h3, h4, if_false]
    rcases w with _ | ⟨b, w⟩
    · rfl
    · exact gaps_word (b :: w) 0 (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp)

theorem gaps_isWord {m v : ℕ} (h : isWord m v) (s : ℕ) (r : List Char) :
    gaps (unp m v ++ r) s = gaps r 0 := by
  rw [gaps_app, gaps_word _ _ h.2.2 fun e => by
    have := unp_length m v; rw [e] at this; simp only [List.length_nil] at this; have := h.1; omega]
  rfl

/-- A piece of whole lines, `x` its lines and what they say. -/
structure Lns (ps : List (ℕ × ℕ)) (l : List Char) (x : List (List Tok)) (a : Src) : Prop where
  lex : ∀ r, lines (lex (l ++ r) 0 0 0) = x ++ lines (lex r 0 0 0)
  blk : block ps x = some a
  gap : gaps l 0 = some 0

theorem Lns.app {ps : List (ℕ × ℕ)} {l m : List Char} {x y : List (List Tok)} {a b : Src}
    (h : Lns ps l x a) (g : Lns ps m y b) : Lns ps (l ++ m) (x ++ y) (a.app b) :=
  ⟨fun r => by rw [List.append_assoc, h.lex, g.lex, List.append_assoc], block_app ps x y a b h.blk g.blk,
    by rw [gaps_app, h.gap]; exact g.gap⟩

/-! ## Node lines -/

/-- A kind of node line: the characters after the name, their words, the exported node and the
text's node with id `0`, and the phase entries. -/
structure Tm where
  len : ℕ
  val : ℕ
  toks : List Tok
  n : DNode
  m : DNode
  es : Option (List (Tok × Ex))

def Tm.node (t : Tm) (g : ℕ) : DNode := { t.m with id := g, ph := if t.es.isSome then 4 * g else t.m.ph }

def Tm.src (t : Tm) (g : ℕ) : Src :=
  { nodes := [t.node g], phases := match t.es with | some es => [(g, es)] | none => [],
    dims := match t.es with | some _ => [(g, t.m.dim)] | none => [] }

/-- What the kernel checks of a line's characters. -/
noncomputable def Tm.lx (t : Tm) : Bool :=
  andK (Nat.blt t.val (Nat.pow 256 t.len)) (andK (Nat.beq (Nat.mod t.val 256) 10)
    (andK (decide (lexK (unp t.len t.val) 0 0 0 = t.toks ++ [.p 10]) &&
        decide (gaps (unp t.len t.val) 0 = some 0)) (andK (decide (.p 10 ∉ t.toks))
      (andK (Nat.blt 0 t.len) (notK (alnum (Nat.div t.val (Nat.pow 256 (Nat.pred t.len)))))))))

/-- The names of a line kind, with their uses. -/
def namesT (t : Tm) : List (ℕ × ℕ) := uses false 0 0 t.toks.tail

structure TmOK (ps : List (ℕ × ℕ)) (t : Tm) : Prop where
  lx : t.lx = true
  par : ∀ g s n, param (.w g s n :: t.toks) = []
  line : ∀ g s n, line ps (.w g s n :: t.toks) = some (t.src g)
  eq : t.toks.head? = some (.p 61)

theorem ends_unp {m v : ℕ} (hm : 0 < m) (h : alnum (v % 256) = false) : Ends (unp m v) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e := unp_add k 1 (v / 256) (v % 256) (by simpa using Nat.mod_lt v (by omega))
  rw [pow_one, show v / 256 * 256 + v % 256 = v by omega] at e
  refine ⟨_, _, e, ?_⟩
  have : (v % 256).isValidChar := .inl (by have := Nat.mod_lt v (show 0 < 256 by omega); omega)
  simpa [Char.ofNat, this, Char.toNat, Char.ofNatAux] using h

theorem brk_unp {m v : ℕ} (hv : v < 256 ^ m) (hm : 0 < m) (h : alnum (v / 256 ^ (m - 1)) = false)
    (r : List Char) : brk (unp m v ++ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro a t e
  simp only [unp, List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have hq : v / 256 ^ k < 256 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hv; omega)
  have : (v / 256 ^ k).isValidChar := .inl (by omega)
  rw [Nat.mod_eq_of_lt hq]
  simpa [Char.ofNat, this, Char.toNat, Char.ofNatAux] using h

/-- Four blanks. -/
def ind : ℕ := 0x20202020

theorem lex_ind (r : List Char) : lex (unp 4 ind ++ r) 0 0 0 = lex r 0 0 0 := by
  have h : Ends (unp 4 ind) := ends_unp (by omega) (by decide)
  rw [lex_app h, show lex (unp 4 ind) 0 0 0 = [] by decide +kernel, List.nil_append]

theorem nodeLine {ps : List (ℕ × ℕ)} {t : Tm} (h : TmOK ps t) {m v : ℕ} (hw : isWord m v) :
    ∃ x, Lns ps (segC [(4, ind), (m, v), (t.len, t.val)]) x (t.src v) ∧ x.flatMap param = [] ∧
      x.flatMap names = namesT t := by
  have h1 := h.lx
  simp only [Tm.lx, andK_eq, notK_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq,
    lexK_eq, Bool.not_eq_true'] at h1
  obtain ⟨a1, a2, ⟨a3, a7⟩, a4, a5, a6⟩ := h1
  have hE : Ends (unp t.len t.val) := ends_unp a5 (by
    rw [show t.val % 256 = 10 from a2]; decide)
  obtain ⟨s, n, e⟩ := lex_isWord hw
  have key : ∀ r, lex (segC [(4, ind), (m, v), (t.len, t.val)] ++ r) 0 0 0 =
      (.w v s n :: t.toks) ++ .p 10 :: lex r 0 0 0 := fun r => by
    simp only [segC, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [lex_ind, e _ (brk_unp a1 a5 a6 r), lex_app hE, a3]
    simp
  have hno : .p 10 ∉ (.w v s n :: t.toks) := by simpa using a4
  refine ⟨[.w v s n :: t.toks], ⟨fun r => ?_, ?_, ?_⟩, by simp [h.par], ?_⟩
  · rw [key, lines_app, lines_one _ hno]
  · simp [block, h.line, app_nil]
  · simp only [segC, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [gaps_app, show gaps (unp 4 ind) 0 = some 4 by decide +kernel, Option.bind_some,
      gaps_isWord hw, a7]
  · have he := h.eq
    unfold namesT
    cases ht : t.toks with
    | nil => rw [ht] at he; simp at he
    | cons b r =>
      rw [ht] at he
      simp only [List.head?_cons, Option.some.injEq] at he
      subst he
      simp [names]

/-! ## Node pieces -/

noncomputable def eqI (a b : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun b => List.rec true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec false (fun y b _ => andK (Nat.beq x y) (ih b)) b) a b

theorem eqI_ok : ∀ a b : List ℕ, eqI a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | x :: a, y :: b, h => by
    have h' : andK (Nat.beq x y) (eqI a b) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    rw [h'.1, eqI_ok a b h'.2]

noncomputable def eqN (n m : DNode) : Bool :=
  andK (kindK n.kind m.kind) (andK (Nat.beq n.dim m.dim) (andK (Nat.beq n.ph m.ph)
    (andK (eqI n.outs m.outs) (eqI n.ins m.ins))))

theorem eqN_ok {n m : DNode} (h : eqN n m = true) : n = { m with id := n.id } := by
  simp only [eqN, andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a := eqI_ok _ _ h4
  have b := eqI_ok _ _ h5
  obtain ⟨i, k, d, p, o, l⟩ := n
  have hk := kindK_ok _ _ h1
  simp only at a b h2 h3 hk
  simp only [hk, a, b, h2, h3]

/-- A piece of node lines: its number, the length of its names, and each line's kind. -/
structure NP where
  N : ℕ
  nl : ℕ
  ts : List ℕ

def segN (nl v : ℕ) (t : Tm) : List Seg := [(4, ind), (nl, v), (t.len, t.val)]

/-- `name`, for the kernel. -/
noncomputable def nameK (c : ℕ) : Bool :=
  andK (letter? (Nat.div c (Nat.pow 2 (Nat.mul 8 (Nat.div (Nat.log2 c) 8))))) (notK (List.rec false
    (fun x _ ih => orK (Nat.beq c x) ih)
    [6580589, 427071729268, 7103860, 2003399269, 115923054064755, 31372865378284659, 126870673449330, 6451064, 125780002955636, 30515246123868524, 418498243705, 69, 73, 28777, 6649968, 1936814708, 7563630, 6516595,
      426952976750, 1668247673, 24947, 452823639416]))

theorem nameK_eq (c : ℕ) : nameK c = name c := by
  have h : taken = [6580589, 427071729268, 7103860, 2003399269, 115923054064755, 31372865378284659, 126870673449330, 6451064, 125780002955636, 30515246123868524, 418498243705, 69, 73, 28777, 6649968, 1936814708, 7563630, 6516595,
      426952976750, 1668247673, 24947, 452823639416] := by decide +kernel
  simp only [nameK, name, h, andK_eq, notK_eq, orK_eq, List.any_cons, List.any_nil]
  rfl

noncomputable def goT (ν : ℕ → ℕ) (tb : ℕ → Tm) (N nl : ℕ) (k : List DNode → Bool) (ts : List ℕ) :
    ℕ → List DNode → Bool :=
  List.rec (motive := fun _ => ℕ → List DNode → Bool) (fun a ns => andK (Nat.beq a N) (k ns))
    (fun i _ ih a ns => List.rec false (fun n ns _ =>
      andK (eqN n (tb i).n) (andK (Nat.blt (ν n.id) (Nat.pow 256 nl)) (andK (alK nl (ν n.id)) (andK (nameK (ν n.id))
        (ih (Nat.add (Nat.mul a (Nat.pow 256 (Nat.add (Nat.add 4 nl) (tb i).len)))
          (Nat.add (Nat.mul (Nat.add (Nat.mul ind (Nat.pow 256 nl)) (ν n.id)) (Nat.pow 256 (tb i).len))
            (tb i).val)) ns))))) ns) ts

/-- The exported nodes with their line kinds, named by `ν` in `nl` letters. -/
def NL (ν : ℕ → ℕ) (tb : ℕ → Tm) (nl : ℕ) (x : DNode × ℕ) : Prop :=
  isWord nl (ν x.1.id) ∧ x.1 = { (tb x.2).n with id := x.1.id } ∧ name (ν x.1.id) = true

theorem goT_ok {ν : ℕ → ℕ} {tb : ℕ → Tm} {N nl : ℕ} {k : List DNode → Bool} (hl : 0 < nl) :
    ∀ (ts : List ℕ) (a : ℕ) (ns : List DNode), goT ν tb N nl k ts a ns = true →
      ∃ (q : List (DNode × ℕ)) (ns' : List DNode), ns = q.map Prod.fst ++ ns' ∧
        (∀ x ∈ q, NL ν tb nl x) ∧ packS (q.flatMap fun x => segN nl (ν x.1.id) (tb x.2)) a = N ∧
        k ns' = true ∧ q.map Prod.snd = ts
  | [], a, ns, h => by
    have h' : andK (Nat.beq a N) (k ns) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    exact ⟨[], ns, rfl, by simp, h'.1, h'.2, rfl⟩
  | i :: ts, a, [], h => absurd h Bool.false_ne_true
  | i :: ts, a, n :: ns, h => by
    have h' : andK _ (andK _ (andK _ (andK _ (goT ν tb N nl k ts _ ns)))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨h1, h2, h3, h5, h4⟩ := h'
    obtain ⟨q, ns', e1, e2, e3, e4, e5⟩ := goT_ok hl ts _ ns h4
    refine ⟨(n, i) :: q, ns', by rw [e1]; rfl, ?_, ?_, e4, by rw [List.map_cons, e5]⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨hl, h2, alK_ok _ _ h3⟩, eqN_ok h1, (nameK_eq _).symm.trans h5⟩
      · exact e2 x hx
    · rw [← e3, List.flatMap_cons]
      simp only [segN, List.cons_append, List.nil_append, packS]
      congr 1
      show _ = a * 256 ^ (4 + nl + (tb i).len) + ((ind * 256 ^ nl + ν n.id) * 256 ^ (tb i).len + (tb i).val)
      ring

noncomputable def goNP (ν : ℕ → ℕ) (tb : ℕ → Tm) (ps : List NP) : List DNode → Bool :=
  List.rec (motive := fun _ => List DNode → Bool) (fun ns => List.rec true (fun _ _ _ => false) ns)
    (fun p _ ih ns => andK (Nat.blt 0 p.nl) (goT ν tb p.N p.nl ih p.ts 1 ns)) ps

/-- What the exported nodes of `q` say in the text. -/
def srcN (ν : ℕ → ℕ) (tb : ℕ → Tm) (q : List (DNode × ℕ)) : Src :=
  { nodes := q.map fun x => (tb x.2).node (ν x.1.id),
    phases := q.flatMap fun x => ((tb x.2).src (ν x.1.id)).phases,
    dims := q.flatMap fun x => ((tb x.2).src (ν x.1.id)).dims }

theorem srcN_app (ν : ℕ → ℕ) (tb : ℕ → Tm) (q r : List (DNode × ℕ)) :
    srcN ν tb (q ++ r) = (srcN ν tb q).app (srcN ν tb r) := by simp [srcN, Src.app]

theorem segN_ok {ν : ℕ → ℕ} {tb : ℕ → Tm} {ps : List (ℕ × ℕ)} (ht : ∀ i, TmOK ps (tb i)) {nl : ℕ}
    {x : DNode × ℕ} (h : NL ν tb nl x) : ∀ y ∈ segN nl (ν x.1.id) (tb x.2), y.ok := by
  have h1 := (ht x.2).lx
  simp only [Tm.lx, andK_eq, Bool.and_eq_true, Nat.blt_eq] at h1
  intro y hy
  simp only [segN, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · show ind < 256 ^ 4; decide
  · exact h.1.2.1
  · exact h1.1

theorem lns_nodes {ν : ℕ → ℕ} {tb : ℕ → Tm} {ps : List (ℕ × ℕ)} (ht : ∀ i, TmOK ps (tb i)) {nl : ℕ} :
    ∀ q : List (DNode × ℕ), (∀ x ∈ q, NL ν tb nl x) →
      ∃ x, Lns ps (segC (q.flatMap fun x => segN nl (ν x.1.id) (tb x.2))) x (srcN ν tb q) ∧ x.flatMap param = [] ∧
        x.flatMap names = (q.map Prod.snd).flatMap fun i => namesT (tb i)
  | [], _ => ⟨[], ⟨fun r => rfl, rfl, rfl⟩, rfl, rfl⟩
  | y :: q, h => by
    obtain ⟨x, h1, h2, h5⟩ := lns_nodes ht q fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨x', h3, h4, h6⟩ := nodeLine (ht y.2) (h y List.mem_cons_self).1
    refine ⟨x' ++ x, ?_, by rw [params_app, h4, h2]; rfl, by
      rw [List.flatMap_append, h6, h5, List.map_cons, List.flatMap_cons]⟩
    have e1 : segC ((y :: q).flatMap fun x => segN nl (ν x.1.id) (tb x.2)) =
        segC [(4, ind), (nl, ν y.1.id), ((tb y.2).len, (tb y.2).val)] ++
          segC (q.flatMap fun x => segN nl (ν x.1.id) (tb x.2)) := by
      simp only [segC, segN, List.flatMap_cons, List.flatMap_append]
    have e2 : srcN ν tb (y :: q) = ((tb y.2).src (ν y.1.id)).app (srcN ν tb q) := by
      simp [srcN, Src.app, Tm.src]
    rw [e1, e2]
    exact h3.app h1

/-- The string `s` makes the number `N`. -/
def Pc (s : String) (N : ℕ) : Prop := ∃ l, s = String.ofList l ∧ goC l 1 N = true

theorem goNP_ok {ν : ℕ → ℕ} {tb : ℕ → Tm} {ps : List (ℕ × ℕ)} (ht : ∀ i, TmOK ps (tb i)) :
    ∀ (qs : List NP) (ns : List DNode) (ss : List String), goNP ν tb qs ns = true →
      List.Forall₂ (fun s (p : NP) => Pc s p.N) ss qs →
      ∃ (q : List (DNode × ℕ)) (ls : List (List Char)) (x : List (List Tok)),
        ns = q.map Prod.fst ∧ (∀ y ∈ q, ∃ nl, NL ν tb nl y) ∧
        List.Forall₂ (fun s l => s = String.ofList l) ss ls ∧ Lns ps ls.flatten x (srcN ν tb q) ∧
        x.flatMap param = [] ∧ x.flatMap names = (qs.flatMap (·.ts)).flatMap fun i => namesT (tb i)
  | [], ns, ss, h, hs => by
    cases hs
    cases ns with
    | nil => exact ⟨[], [], [], rfl, by simp, .nil, ⟨fun r => rfl, rfl, rfl⟩, rfl, rfl⟩
    | cons n ns => exact absurd h Bool.false_ne_true
  | p :: qs, ns, ss, h, hs => by
    have h' : andK _ (goT ν tb p.N p.nl (goNP ν tb qs) p.ts 1 ns) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq] at h'
    cases hs with
    | @cons s _ ss _ hp hs =>
      obtain ⟨q, ns', e1, e2, e3, e4, e5⟩ := goT_ok h'.1 _ _ _ h'.2
      obtain ⟨q', ls, x, f1, f2, f3, f4, f5, f6⟩ := goNP_ok ht qs ns' ss e4 hs
      obtain ⟨l, l1, l2⟩ := hp
      have hl := goC_eq (s := q.flatMap fun x => segN p.nl (ν x.1.id) (tb x.2)) (fun y hy => by
        obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
        exact segN_ok ht (e2 z hz) y hy) l2 e3
      obtain ⟨x', g1, g2, g3⟩ := lns_nodes ht q e2
      refine ⟨q ++ q', l :: ls, x' ++ x, by rw [e1, f1, List.map_append], fun y hy => ?_,
        .cons l1 f3, ?_, by rw [params_app, g2, f5]; rfl, by
        rw [List.flatMap_append, g3, f6, e5, List.flatMap_cons, List.flatMap_append]⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact ⟨_, e2 y hy⟩
        · exact f2 y hy
      · rw [List.flatten_cons, srcN_app, hl]
        exact g1.app f4

/-! ## Wire pieces -/

/-- The characters after a name in a wire: `.out0 -- `, `.in1, ` or `.in1` and the line's end. -/
structure Wt where
  len : ℕ
  val : ℕ
  c : ℕ
  s : ℕ
  out : Bool
  k : ℕ

/-- A wire's form: the lengths of its two names and what follows each. -/
structure Ws where
  la : ℕ
  a : Wt
  lb : ℕ
  b : Wt

/-- The state of `gaps` after what follows a name in a wire, `e` its last words. -/
def endG (e : List Tok) : ℕ := if e = [.p 10] then 0 else if e = [.p 44] then 4 else 2

noncomputable def Wt.lx (t : Wt) (e : List Tok) : Bool :=
  andK (Nat.blt t.val (Nat.pow 256 t.len)) (andK (notK (alnum (Nat.mod t.val 256)))
    (andK (decide (lexK (unp t.len t.val) 0 0 0 = .p 46 :: .w t.c t.s t.k :: e) &&
        decide (gaps (unp t.len t.val) 0 = some (endG e)))
      (andK (Nat.blt 0 t.len) (andK (notK (alnum (Nat.div t.val (Nat.pow 256 (Nat.pred t.len)))))
        (decide (side t.c t.s = some t.out))))))

theorem Wt.word {t : Wt} {e : List Tok} (h : t.lx e = true) {m v : ℕ} (hw : isWord m v) :
    side t.c t.s = some t.out ∧ t.val < 256 ^ t.len ∧
      (∀ s r, gaps (unp m v ++ (unp t.len t.val ++ r)) s = gaps r (endG e)) ∧ ∃ s n, ∀ r,
      lex (unp m v ++ (unp t.len t.val ++ r)) 0 0 0 =
        .w v s n :: .p 46 :: .w t.c t.s t.k :: (e ++ lex r 0 0 0) := by
  simp only [Wt.lx, andK_eq, notK_eq, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, lexK_eq,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, ⟨h3, h7⟩, h4, h5, h6⟩ := h
  obtain ⟨s, n, e⟩ := lex_isWord hw
  exact ⟨h6, h1, fun s r => by rw [gaps_isWord hw, gaps_app, h7]; rfl, s, n, fun r => by
    rw [e _ (brk_unp h1 h4 h5 r), lex_app (ends_unp h4 h2), h3]; rfl⟩

/-- The characters `l` list the wires `ws`, a comma after each. -/
def WLex (l : List Char) (ws : List (Port × Port)) : Prop :=
  (∀ s, (gaps l s).isSome) ∧ ∃ T, (∀ r, lex (l ++ r) 0 0 0 = T ++ lex r 0 0 0) ∧ .p 10 ∉ T ∧
    (T = [] ∨ ∃ g s n T', T = .w g s n :: .p 46 :: T') ∧
    ∀ r ws', wires r = some ws' → wires (T ++ r) = some (ws ++ ws')

theorem WLex.nil : WLex [] [] := ⟨fun _ => rfl, [], fun _ => rfl, by simp, .inl rfl, fun _ _ h => h⟩

theorem WLex.app {l m : List Char} {u v : List (Port × Port)} (h : WLex l u) (g : WLex m v) :
    WLex (l ++ m) (u ++ v) := by
  obtain ⟨a0, T, a1, a2, a3, a4⟩ := h
  obtain ⟨b0, T', b1, b2, b3, b4⟩ := g
  refine ⟨fun s => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (a0 s)
    rw [gaps_app, hu]; exact b0 u, T ++ T', fun r => by rw [List.append_assoc, a1, b1, List.append_assoc],
    by simp [a2, b2], ?_, fun r ws' h => ?_⟩
  · rcases a3 with rfl | ⟨g, s, n, T'', rfl⟩
    · exact b3
    · exact .inr ⟨g, s, n, T'' ++ T', rfl⟩
  · rw [List.append_assoc, List.append_assoc]
    exact a4 _ _ (b4 _ _ h)

def segW (w : Ws) (g h : ℕ) : List Seg := [(w.la, g), (w.a.len, w.a.val), (w.lb, h), (w.b.len, w.b.val)]

def portsW (w : Ws) (g h : ℕ) : Port × Port := (⟨g, w.a.out, w.a.k⟩, ⟨h, w.b.out, w.b.k⟩)

theorem wlex_one {w : Ws} (h1 : w.a.lx [.p 45, .p 45] = true) (h2 : w.b.lx [.p 44] = true) {g h : ℕ}
    (hg : isWord w.la g) (hh : isWord w.lb h) : WLex (segC (segW w g h)) [portsW w g h] := by
  obtain ⟨s1, -, g1, s, n, e⟩ := Wt.word h1 hg
  obtain ⟨s2, -, g2, s', n', e'⟩ := Wt.word h2 hh
  refine ⟨fun x => by
    simp only [segC, segW, List.flatMap_cons, List.flatMap_nil]
    rw [g1, g2]; rfl, [.w g s n, .p 46, .w w.a.c w.a.s w.a.k, .p 45, .p 45, .w h s' n', .p 46,
    .w w.b.c w.b.s w.b.k, .p 44], fun r => ?_, by simp, .inr ⟨_, _, _, _, rfl⟩, fun r ws' hr => ?_⟩
  · simp only [segC, segW, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [e, e']; rfl
  · simp only [List.cons_append, List.nil_append]
    unfold wires
    simp [s1, s2, hr, portsW]

/-- The last wire, before the line's end. -/
theorem wlex_last {w : Ws} (h1 : w.a.lx [.p 45, .p 45] = true) (h2 : w.b.lx [.p 10] = true) {g h : ℕ}
    (hg : isWord w.la g) (hh : isWord w.lb h) : ∃ T, (∀ r, lex (segC (segW w g h) ++ r) 0 0 0 =
      T ++ .p 10 :: lex r 0 0 0) ∧ .p 10 ∉ T ∧ (∃ g s n T', T = .w g s n :: .p 46 :: T') ∧
      wires T = some [portsW w g h] ∧ ∀ s, gaps (segC (segW w g h)) s = some 0 := by
  obtain ⟨s1, -, g1, s, n, e⟩ := Wt.word h1 hg
  obtain ⟨s2, -, g2, s', n', e'⟩ := Wt.word h2 hh
  refine ⟨[.w g s n, .p 46, .w w.a.c w.a.s w.a.k, .p 45, .p 45, .w h s' n', .p 46,
    .w w.b.c w.b.s w.b.k], fun r => ?_, by simp, ⟨_, _, _, _, rfl⟩, ?_, fun x => by
    simp only [segC, segW, List.flatMap_cons, List.flatMap_nil]
    rw [g1, g2]; rfl⟩
  · simp only [segC, segW, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [e, e']; rfl
  · unfold wires
    simp [s1, s2, portsW]

section
variable (ν pk π ρ : ℕ → ℕ) (sw : ℕ → Bool) (P K W : ℕ) (wb : ℕ → Ws)

/-- The keys of wire `j`'s first and second printed port. -/
noncomputable def kA (j : ℕ) : ℕ := ifK (sw j) (Nat.div (pk (π j)) (Nat.pow 2 K)) (Nat.mod (pk (π j)) (Nat.pow 2 K))
noncomputable def kB (j : ℕ) : ℕ := ifK (sw j) (Nat.mod (pk (π j)) (Nat.pow 2 K)) (Nat.div (pk (π j)) (Nat.pow 2 K))

noncomputable def nA (j : ℕ) : ℕ := ν (Nat.div (kA pk π sw K j) (Nat.mul 2 P))
noncomputable def nB (j : ℕ) : ℕ := ν (Nat.div (kB pk π sw K j) (Nat.mul 2 P))

noncomputable def keyK (u : ℕ) (t : Wt) : Bool :=
  andK (Nat.beq t.k (Nat.mod u P)) (Bool.rec (Nat.beq (Nat.mod (Nat.div u P) 2) 1)
    (Nat.beq (Nat.mod (Nat.div u P) 2) 0) t.out)

noncomputable def lenOK (g l : ℕ) : Bool :=
  andK (Nat.ble (Nat.pow 256 (Nat.sub l 1)) g) (Nat.blt g (Nat.pow 256 l))

/-- Wire `j` has the form `w`. -/
noncomputable def wchk (j : ℕ) (w : Ws) : Bool :=
  andK (Nat.blt (π j) W) (andK (Nat.beq (ρ (π j)) j) (andK (keyK P (kA pk π sw K j) w.a)
    (andK (keyK P (kB pk π sw K j) w.b) (andK (lenOK (nA ν pk π sw P K j) w.la)
      (lenOK (nB ν pk π sw P K j) w.lb)))))

/-- The number `a` with wire `j` after it. -/
noncomputable def wnum (a j : ℕ) (w : Ws) : ℕ :=
  Nat.add (Nat.mul a (Nat.pow 256 (Nat.add (Nat.add w.la w.a.len) (Nat.add w.lb w.b.len))))
    (Nat.add (Nat.mul (Nat.add (Nat.mul (nA ν pk π sw P K j) (Nat.pow 256 w.a.len)) w.a.val)
      (Nat.pow 256 (Nat.add w.lb w.b.len)))
      (Nat.add (Nat.mul (nB ν pk π sw P K j) (Nat.pow 256 w.b.len)) w.b.val))

theorem wnum_eq (a j : ℕ) (w : Ws) : wnum ν pk π sw P K a j w =
    packS (segW w (nA ν pk π sw P K j) (nB ν pk π sw P K j)) a := by
  simp only [segW, packS]
  show a * 256 ^ (w.la + w.a.len + (w.lb + w.b.len)) + ((nA ν pk π sw P K j * 256 ^ w.a.len + w.a.val) *
    256 ^ (w.lb + w.b.len) + (nB ν pk π sw P K j * 256 ^ w.b.len + w.b.val)) = _
  ring

noncomputable def goS (N : ℕ) (k : ℕ → Bool) (ss : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a j => andK (Nat.beq a N) (k j))
    (fun i _ ih a j => andK (wchk ν pk π ρ sw P K W j (wb i))
      (ih (wnum ν pk π sw P K a j (wb i)) (Nat.succ j))) ss

/-- A piece of wires: its number and each wire's form. -/
structure WP where
  N : ℕ
  ss : List ℕ

noncomputable def goWP (z : Ws) (Nz : ℕ) (ps : List WP) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun j => andK (Nat.beq (Nat.succ j) W)
      (andK (wchk ν pk π ρ sw P K W j z) (Nat.beq (wnum ν pk π sw P K 1 j z) Nz)))
    (fun p _ ih j => goS ν pk π ρ sw P K W wb p.N ih p.ss 1 j) ps

variable {ν pk π ρ sw P K W wb}

theorem wchk_ok {j : ℕ} {w : Ws} (hw : ∀ i < W, (∃ m, isWord m (ν (pk i % 2 ^ K / (2 * P)))) ∧
      ∃ m, isWord m (ν (pk i / 2 ^ K / (2 * P)))) (h : wchk ν pk π ρ sw P K W j w = true) :
    isWord w.la (nA ν pk π sw P K j) ∧ isWord w.lb (nB ν pk π sw P K j) ∧ ∀ ws,
      goW ν pk π ρ sw P K W ws (j + 1) = true →
      goW ν pk π ρ sw P K W (portsW w (nA ν pk π sw P K j) (nB ν pk π sw P K j) :: ws) j = true := by
  simp only [wchk, lenOK, andK_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8⟩ := h
  obtain ⟨⟨m, hm⟩, m', hm'⟩ := hw _ h1
  have hA : ∃ m, isWord m (nA ν pk π sw P K j) := by
    unfold nA kA; rw [ifK_eq]; cases sw j
    · exact ⟨m, hm⟩
    · exact ⟨m', hm'⟩
  have hB : ∃ m, isWord m (nB ν pk π sw P K j) := by
    unfold nB kB; rw [ifK_eq]; cases sw j
    · exact ⟨m', hm'⟩
    · exact ⟨m, hm⟩
  obtain ⟨_, hA⟩ := hA
  obtain ⟨_, hB⟩ := hB
  refine ⟨isWord_len hA h5 h6, isWord_len hB h7 h8, fun ws hws => ?_⟩
  have pA : isP ν P ⟨nA ν pk π sw P K j, w.a.out, w.a.k⟩ (kA pk π sw K j) = true := by
    simp only [keyK, andK_eq, Bool.and_eq_true] at h3
    simp only [isP, andK_eq, Bool.and_eq_true]
    exact ⟨Nat.beq_refl _, h3.1, h3.2⟩
  have pB : isP ν P ⟨nB ν pk π sw P K j, w.b.out, w.b.k⟩ (kB pk π sw K j) = true := by
    simp only [keyK, andK_eq, Bool.and_eq_true] at h4
    simp only [isP, andK_eq, Bool.and_eq_true]
    exact ⟨Nat.beq_refl _, h4.1, h4.2⟩
  show andK _ (andK _ (andK _ (goW ν pk π ρ sw P K W ws _))) = true
  simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq, ifK_eq]
  refine ⟨h1, h2, ?_, hws⟩
  simp only [kA, kB, ifK_eq] at pA pB
  cases hs : sw j <;> simp only [hs, Bool.cond_true, Bool.cond_false] at pA pB ⊢
  · simp only [Bool.and_eq_true]; exact ⟨pA, pB⟩
  · simp only [Bool.and_eq_true]; exact ⟨pB, pA⟩

theorem segW_ok {w : Ws} {e : List Tok} (h1 : w.a.lx [.p 45, .p 45] = true) (h2 : w.b.lx e = true)
    {g h : ℕ} (hg : isWord w.la g) (hh : isWord w.lb h) : ∀ x ∈ segW w g h, x.ok := by
  intro x hx
  simp only [segW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hg.2.1
  · exact (Wt.word h1 hg).2.1
  · exact hh.2.1
  · exact (Wt.word h2 hh).2.1

theorem goS_ok (hw : ∀ i < W, (∃ m, isWord m (ν (pk i % 2 ^ K / (2 * P)))) ∧
      ∃ m, isWord m (ν (pk i / 2 ^ K / (2 * P))))
    (ht : ∀ i, (wb i).a.lx [.p 45, .p 45] = true ∧ (wb i).b.lx [.p 44] = true)
    {N : ℕ} {k : ℕ → Bool} : ∀ (ss : List ℕ) (a j : ℕ), goS ν pk π ρ sw P K W wb N k ss a j = true →
    ∃ (ws : List (Port × Port)) (g : List Seg), (∀ x ∈ g, x.ok) ∧ packS g a = N ∧ WLex (segC g) ws ∧
      k (j + ws.length) = true ∧ ∀ r, goW ν pk π ρ sw P K W r (j + ws.length) = true →
        goW ν pk π ρ sw P K W (ws ++ r) j = true
  | [], a, j, h => by
    have h' : andK (Nat.beq a N) (k j) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    exact ⟨[], [], by simp, h'.1, WLex.nil, h'.2, fun r hr => hr⟩
  | i :: ss, a, j, h => by
    have h' : andK _ (goS ν pk π ρ sw P K W wb N k ss _ (j + 1)) = true := h
    simp only [andK_eq, Bool.and_eq_true] at h'
    obtain ⟨c1, c2, c3⟩ := wchk_ok hw h'.1
    obtain ⟨ws, g, e1, e2, e3, e4, e5⟩ := goS_ok hw ht ss _ _ h'.2
    have hl : ∀ x : Port × Port, j + (x :: ws).length = j + 1 + ws.length := fun x => by
      rw [List.length_cons]; omega
    refine ⟨portsW (wb i) (nA ν pk π sw P K j) (nB ν pk π sw P K j) :: ws, segW (wb i) (nA ν pk π sw P K j) (nB ν pk π sw P K j) ++ g, fun x hx => ?_, ?_,
      ?_, by rw [hl]; exact e4, fun r hr => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact segW_ok (ht i).1 (ht i).2 c1 c2 x hx
      · exact e1 x hx
    · rw [wnum_eq] at e2
      simpa [segW, packS] using e2
    · have := (wlex_one (ht i).1 (ht i).2 c1 c2).app e3
      simpa [segC, List.flatMap_append] using this
    · rw [hl] at hr
      exact c3 _ (e5 r hr)

theorem goWP_ok (hw : ∀ i < W, (∃ m, isWord m (ν (pk i % 2 ^ K / (2 * P)))) ∧
      ∃ m, isWord m (ν (pk i / 2 ^ K / (2 * P))))
    (ht : ∀ i, (wb i).a.lx [.p 45, .p 45] = true ∧ (wb i).b.lx [.p 44] = true) {z : Ws} {Nz : ℕ}
    (hz : z.a.lx [.p 45, .p 45] = true ∧ z.b.lx [.p 10] = true) {sz : String} (hsz : Pc sz Nz) :
    ∀ (qs : List WP) (ss : List String) (j : ℕ), goWP ν pk π ρ sw P K W wb z Nz qs j = true →
      List.Forall₂ (fun s (p : WP) => Pc s p.N) ss qs →
      ∃ (ws : List (Port × Port)) (ls : List (List Char)) (T : List Tok),
        List.Forall₂ (fun s l => s = String.ofList l) (ss ++ [sz]) ls ∧
        (∀ r, lex (ls.flatten ++ r) 0 0 0 = T ++ .p 10 :: lex r 0 0 0) ∧ .p 10 ∉ T ∧
        (∃ g s n T', T = .w g s n :: .p 46 :: T') ∧ wires T = some ws ∧
        goW ν pk π ρ sw P K W ws j = true ∧ ∀ s, gaps ls.flatten s = some 0
  | [], ss, j, h, hs => by
    cases hs
    have h' : andK _ (andK _ _) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨c1, c2, c3⟩ := wchk_ok hw h2
    obtain ⟨l, l1, l2⟩ := hsz
    rw [wnum_eq] at h3
    have hl := goC_eq (segW_ok hz.1 hz.2 c1 c2) l2 h3
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := wlex_last hz.1 hz.2 c1 c2
    refine ⟨_, [l], T, .cons l1 .nil, fun r => ?_, t2, t3, t4, c3 [] ?_, fun s => by
      rw [hl, List.flatten_cons, List.flatten_nil, List.append_nil]; exact t5 s⟩
    · rw [← t1 r, hl]; simp
    · show Nat.beq (j + 1) W = true
      rw [← h1]; exact Nat.beq_refl _
  | p :: qs, ss, j, h, hs => by
    cases hs with
    | @cons s _ ss _ hp hs =>
      obtain ⟨ws, g, e1, e2, e3, e4, e5⟩ := goS_ok hw ht _ _ _ h
      obtain ⟨ws', ls, T, f1, f2, f3, f4, f5, f6, f7⟩ := goWP_ok hw ht hz hsz qs ss _ e4 hs
      obtain ⟨l, l1, l2⟩ := hp
      have hl := goC_eq e1 l2 e2
      obtain ⟨a0, T', a1, a2, a3, a4⟩ := e3
      refine ⟨ws ++ ws', l :: ls, T' ++ T, .cons l1 f1, fun r => ?_, by simp [a2, f3], ?_,
        a4 _ _ f5, e5 _ f6, fun s => by
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (a0 s)
          rw [List.flatten_cons, gaps_app, hl, hu]; exact f7 u⟩
      · rw [List.flatten_cons, List.append_assoc, hl, a1, f2, List.append_assoc]
      · rcases a3 with rfl | ⟨g, s, n, T'', rfl⟩
        · exact f4
        · exact ⟨g, s, n, T'' ++ T, rfl⟩

end

end ArchytasZX.Read
