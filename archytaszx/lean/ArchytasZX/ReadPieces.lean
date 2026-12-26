/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadRender
import ArchytasZX.ReadFin

/-! # A text in pieces read as an exported diagram -/

namespace ArchytasZX.Read

open DBridge KRec

/-- The phase index of the exported node against the text's entries, by the kind. -/
def TPh (E : Env) (t : Tm) : Prop :=
  match t.n.kind with
  | .Z | .X => (t.es = none → t.m.ph = 0) ∧
      ∀ k < E.dimv t.n.dim, ex (phaseAt (t.es.getD []) k) = ex (E.phase t.n.ph k)
  | .B | .S => t.es = none ∧ E.dimv t.n.ph = t.m.ph ∧ 0 < t.m.ph
  | .F | .T | .Ti | .W => True
  | _ => False

/-- The text's node of a line kind is the exported one. -/
structure TmE (E : Env) (t : Tm) : Prop where
  kind : t.m.kind = t.n.kind
  dim : t.m.dim = E.dimv t.n.dim
  outs : t.m.outs = t.n.outs.map E.dimv
  ins : t.m.ins = t.n.ins.map E.dimv
  pos : 0 < t.m.dim ∧ (∀ x ∈ t.m.outs, 0 < x) ∧ ∀ x ∈ t.m.ins, 0 < x
  ph : TPh E t

section
variable {ν : ℕ → ℕ} {tb : ℕ → Tm}

theorem phases_cons (x : DNode × ℕ) (q : List (DNode × ℕ)) : (srcN ν tb (x :: q)).phases =
    ((tb x.2).src (ν x.1.id)).phases ++ (srcN ν tb q).phases := by simp [srcN]

theorem lookup_no : ∀ (q : List (DNode × ℕ)) (g : ℕ), (∀ x ∈ q, ν x.1.id ≠ g) →
    (srcN ν tb q).phases.lookup g = none
  | [], _, _ => rfl
  | x :: q, g, h => by
    have ih := lookup_no q g fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx : (g == ν x.1.id) = false := by
      have := h x List.mem_cons_self
      simp only [beq_eq_false_iff_ne]; exact fun e => this e.symm
    rw [phases_cons]
    unfold Tm.src
    cases (tb x.2).es with
    | none => simpa using ih
    | some es => simp only [List.singleton_append, List.lookup_cons, hx]; exact ih

theorem lookup_yes : ∀ (q : List (DNode × ℕ)), (q.Pairwise fun a b => ν a.1.id ≠ ν b.1.id) →
    ∀ x ∈ q, (srcN ν tb q).phases.lookup (ν x.1.id) = (tb x.2).es
  | [], _, _, h => absurd h (by simp)
  | y :: q, hp, x, hx => by
    rw [List.pairwise_cons] at hp
    rw [phases_cons]
    unfold Tm.src
    rcases List.mem_cons.1 hx with rfl | hx
    · have := lookup_no (tb := tb) q (ν x.1.id) fun z hz => (hp.1 z hz).symm
      cases (tb x.2).es with
      | none => simpa using this
      | some es => simp [List.lookup_cons]
    · have ih := lookup_yes q hp.2 x hx
      have hne : (ν x.1.id == ν y.1.id) = false := by
        simp only [beq_eq_false_iff_ne]; exact (hp.1 x hx).symm
      cases (tb y.2).es with
      | none => simpa using ih
      | some es => simp only [List.singleton_append, List.lookup_cons, hne]; exact ih

end

/-- The ids are the places, the names increase; the legs number `c`. -/
noncomputable def goI (ν : ℕ → ℕ) (ns : List DNode) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ c => Nat.beq c 0)
    (fun n _ ih lo la c => andK (Nat.beq lo n.id) (andK (Nat.ble la (ν n.id))
      (andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) c)
        (ih (Nat.succ n.id) (Nat.succ (ν n.id)) (Nat.sub c (Nat.add (lenK n.outs) (lenK n.ins))))))) ns

theorem goI_ok {ν : ℕ → ℕ} : ∀ (ns : List DNode) (lo la c : ℕ), goI ν ns lo la c = true →
    (ns.Pairwise fun a b => a.id < b.id ∧ ν a.id < ν b.id) ∧ (∀ n ∈ ns, lo ≤ n.id ∧ la ≤ ν n.id) ∧
      (ns.map fun n => n.outs.length + n.ins.length).sum = c ∧
      ns.map (·.id) = List.range' lo ns.length
  | [], lo, la, c, h => ⟨.nil, by simp, by simpa using (Nat.eq_of_beq_eq_true h).symm, rfl⟩
  | n :: ns, lo, la, c, h => by
    have h' : andK _ (andK _ (andK _ (goI ν ns _ _ _))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, lenK_eq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    obtain ⟨i1, i2, i3, i4⟩ := goI_ok ns _ _ _ h4
    refine ⟨.cons (fun b hb => ?_) i1, fun b hb => ?_, ?_, ?_⟩
    · have := i2 b hb
      simpa only [Nat.succ_le_iff] using this
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨h1.le, h2⟩
      · have := i2 b hb
        simp only [Nat.succ_eq_add_one] at this
        exact ⟨by omega, by omega⟩
    · rw [List.map_cons, List.sum_cons, i3]
      simp only [Nat.add_eq, Nat.sub_eq] at h3 ⊢
      omega
    · rw [List.map_cons, i4, ← h1, List.length_cons, List.range'_succ]

theorem pkey_node {P : ℕ} {q : Port} (hq : q.pos < P) : pkey P q / (2 * P) = q.node := by
  obtain ⟨b, o', k'⟩ := q
  simp only at hq
  have hP : 0 < P := by omega
  have e1 : pkey P ⟨b, o', k'⟩ / P = 2 * b + (if o' then 0 else 1) := by
    unfold pkey
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [Nat.mul_comm 2 P, ← Nat.div_div_eq_div_mul, e1]
  show _ = b
  split_ifs <;> omega

/-- The ids are the places; `σ` lists them with their names increasing from `la`, `ρ` turns `σ`
back; the legs number `c`. -/
noncomputable def goJ (ν σ ρ : ℕ → ℕ) (N : ℕ) (ns : List DNode) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ c => Nat.beq c 0)
    (fun n _ ih lo la c => andK (Nat.beq lo n.id) (andK (Nat.blt (ρ lo) N)
      (andK (Nat.beq (σ (ρ lo)) lo) (andK (Nat.ble la (ν (σ lo)))
        (andK (Nat.ble (Nat.add (lenK n.outs) (lenK n.ins)) c)
          (ih (Nat.succ lo) (Nat.succ (ν (σ lo)))
            (Nat.sub c (Nat.add (lenK n.outs) (lenK n.ins))))))))) ns

theorem goJ_ok {ν σ ρ : ℕ → ℕ} {N : ℕ} : ∀ (ns : List DNode) (lo la c : ℕ),
    goJ ν σ ρ N ns lo la c = true →
    ns.map (·.id) = List.range' lo ns.length ∧
      (ns.map fun n => n.outs.length + n.ins.length).sum = c ∧
      (∀ i, lo ≤ i → i < lo + ns.length → ρ i < N ∧ σ (ρ i) = i ∧ la ≤ ν (σ i)) ∧
      ∀ i j, lo ≤ i → i < j → j < lo + ns.length → ν (σ i) < ν (σ j)
  | [], lo, la, c, h => ⟨rfl, by simpa using (Nat.eq_of_beq_eq_true h).symm,
      fun i h1 h2 => absurd h2 (by simp; omega), fun i j h1 h2 h3 => absurd h3 (by simp; omega)⟩
  | n :: ns, lo, la, c, h => by
    have h' : andK _ (andK _ (andK _ (andK _ (andK _ (goJ ν σ ρ N ns _ _ _))))) = true := h
    simp only [andK_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, lenK_eq] at h'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
    obtain ⟨i1, i2, i3, i4⟩ := goJ_ok ns _ _ _ h6
    simp only [Nat.succ_eq_add_one] at i1 i3 i4
    refine ⟨?_, ?_, fun i a b => ?_, fun i j a b d => ?_⟩
    · rw [List.map_cons, i1, ← h1, List.length_cons, List.range'_succ]
    · rw [List.map_cons, List.sum_cons, i2]
      simp only [Nat.add_eq, Nat.sub_eq] at h5 ⊢
      omega
    · rw [List.length_cons] at b
      rcases Nat.eq_or_lt_of_le a with rfl | a
      · exact ⟨h2, h3, h4⟩
      · obtain ⟨x, y, z⟩ := i3 i a (by omega)
        exact ⟨x, y, by omega⟩
    · rw [List.length_cons] at d
      rcases Nat.eq_or_lt_of_le a with rfl | a
      · exact (i3 j b (by omega)).2.2
      · exact i4 i j a b (by omega)

/-- The legs at the wires' ends, by number. -/
noncomputable def chkE (T : Tab) (D : Diagram) : Bool :=
  andK (goD T.pk T.P T.K D.wires 0) (andK (Nat.beq (lenK D.wires) T.W)
    (Nat.beq (Nat.add (Nat.add (lenK D.outs) (lenK D.ins)) (Nat.mul 2 T.W)) T.c))

/-- The counts and the leg order; the names increase. -/
noncomputable def chkL (T : Tab) (D : Diagram) : Bool :=
  andK (goI T.ν D.nodes 0 1 T.c) (chkE T D)

/-- The counts and the leg order; the names increase in the order `σ`, which `ρ` turns back. -/
noncomputable def chkR (T : Tab) (w : ℕ) (σ ρ : Tr) (D : Diagram) : Bool :=
  andK (goJ T.ν (acc σ w) (acc ρ w) (lenK D.nodes) D.nodes 0 1 T.c) (chkE T D)

/-- The nodes' ids are their places, their names differ and are not 0; the legs are the ends. -/
structure Legs (T : Tab) (D : Diagram) : Prop where
  ids : D.nodes.map (·.id) = List.range' 0 D.nodes.length
  names : D.nodes.Pairwise fun a b => T.ν a.id ≠ T.ν b.id
  pos : ∀ n ∈ D.nodes, 1 ≤ T.ν n.id
  sum : (D.nodes.map fun n => n.outs.length + n.ins.length).sum = T.c
  ends : chkE T D = true

theorem Legs.of_rise {T : Tab} {D : Diagram} (h : chkL T D = true) : Legs T D := by
  simp only [chkL, andK_eq, Bool.and_eq_true] at h
  obtain ⟨i1, i2, i3, i4⟩ := goI_ok _ _ _ _ h.1
  exact ⟨i4, i1.imp fun h => Nat.ne_of_lt h.2, fun n hn => (i2 n hn).2, i3, h.2⟩

theorem Legs.of_rank (w : ℕ) (σ ρ : Tr) {T : Tab} {D : Diagram} (h : chkR T w σ ρ D = true) : Legs T D := by
  simp only [chkR, andK_eq, Bool.and_eq_true, lenK_eq] at h
  obtain ⟨i1, i2, i3, i4⟩ := goJ_ok _ _ _ _ h.1
  simp only [Nat.zero_add, Nat.zero_le, true_implies] at i3 i4
  have hid : ∀ i (hi : i < D.nodes.length), D.nodes[i].id = i := fun i hi => by
    have := List.getElem_map (·.id) (l := D.nodes) (i := i) (h := by simpa using hi)
    simp only [i1, List.getElem_range', Nat.zero_add, Nat.one_mul] at this
    exact this.symm
  refine ⟨i1, List.pairwise_iff_getElem.2 fun i j hi hj hij e => ?_, fun n hn => ?_, i2, h.2⟩
  · rw [hid i hi, hid j hj] at e
    obtain ⟨a1, a2, -⟩ := i3 i hi
    obtain ⟨b1, b2, -⟩ := i3 j hj
    rcases Nat.lt_trichotomy (acc ρ w i) (acc ρ w j) with g | g | g
    · have := i4 _ _ g b1
      rw [a2, b2] at this; omega
    · rw [← g, a2] at b2; omega
    · have := i4 _ _ g a1
      rw [a2, b2] at this; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
    rw [hid i hi]
    obtain ⟨a1, a2, -⟩ := i3 i hi
    have := (i3 _ a1).2.2
    rwa [a2] at this

theorem wired_of {T : Tab} {D : Diagram} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true)
    (h : Legs T D) : Wired D := by
  obtain ⟨hr, -, -, nsum, h⟩ := h
  simp only [chkE, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq] at h
  obtain ⟨h2, h4, h7⟩ := h
  have hids : (D.nodes.map (·.id)).Nodup := by rw [hr]; exact List.nodup_range'
  have hends : (ends D).length = D.outs.length + D.ins.length + 2 * D.wires.length := by
    have : ∀ ws : List (Port × Port),
        (ws.flatMap fun w => [w.1, w.2]).length = 2 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [ends, List.length_append, this, Diagram.bnd, List.length_append]
  exact wired_of_check hc hids (by rw [nsum, hends, h4, ← h7]; rfl)

theorem matches_of {T : Tab} {X D : Diagram} {E' E : Env} {L : List (ℕ × ℕ)} {off : ℕ}
    (hc : D.check L off = true) (hall : List.Forall₂ (NodeR T.ν E' E) X.nodes D.nodes)
    (h : Legs T D) (h3 : goW T.ν T.pk T.π T.ρ T.s T.P T.K T.W X.wires 0 = true)
    (h5 : X.outs = D.outs.map (renP T.ν)) (h6 : X.ins = D.ins.map (renP T.ν)) :
    Matches E' X E D T.ν T.π T.s := by
  have hwd := wired_of hc h
  obtain ⟨-, ninc, -, -, h⟩ := h
  simp only [chkE, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq] at h
  obtain ⟨h2, h4, h7⟩ := h
  obtain ⟨w1, w2⟩ := goW_ok _ _ h3
  have hD := goD_ok _ _ h2
  have hlen : X.wires.length = D.wires.length := by omega
  refine ⟨hwd, ?_, hall, h5, h6, hlen,
    fun j hj => ?_, fun i hi j hj e => ?_, fun j hj hj' => ?_⟩
  · intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    have := List.pairwise_iff_getElem.1 ninc
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact absurd e (this i j hi hj h)
    · rfl
    · exact absurd e.symm (this j i hj hi h)
  · have := (w2 j (by omega)).1
    simpa [h4] using this
  · have a := (w2 i (by omega)).2.1
    have b := (w2 j (by omega)).2.1
    simp only [Nat.zero_add] at a b
    rw [← a, ← b, e]
  · obtain ⟨a, b, c, d⟩ := hD (T.π j) hj'
    simp only [Nat.zero_add] at c d
    have := (w2 j hj).2.2 _ _ a b (by simpa using c) (by simpa using d)
    simpa using this

/-- The wires of `D` in the order `π`, turned where `sw`. -/
def wiresAt (D : Diagram) (π : ℕ → ℕ) (sw : ℕ → Bool) : List (Port × Port) :=
  (List.range D.wires.length).map fun j => swapIf (sw j) (D.wires.getD (π j) default)

/-- The same match with names read as places. -/
theorem Matches.places {ν π : ℕ → ℕ} {sw : ℕ → Bool} {E' E : Env} {X D : Diagram}
    (M : Matches E' X E D ν π sw) {N : List DNode} {E'' : Env}
    (hN : List.Forall₂ (NodeR id E'' E) N D.nodes) :
    Matches E'' ⟨N, wiresAt D π sw, D.outs, D.ins, []⟩ E D id π sw := by
  refine ⟨M.wired, fun a _ b _ h => h, hN, ?_, ?_, by simp [wiresAt], M.lt, M.pinj, fun j hj hj' => ?_⟩
  · exact (List.map_id' (l := D.outs)).symm
  · exact (List.map_id' (l := D.ins)).symm
  · simp only [wiresAt, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj']
    rfl

theorem Matches.wires_ren {ν π : ℕ → ℕ} {sw : ℕ → Bool} {E' E : Env} {X D : Diagram}
    (M : Matches E' X E D ν π sw) :
    X.wires = (wiresAt D π sw).map fun w => (renP ν w.1, renP ν w.2) := by
  apply List.ext_getElem (by simp [wiresAt, M.len])
  intro j h1 h2
  have hj : j < D.wires.length := by rw [← M.len]; exact h1
  rw [M.wire j h1 (M.lt j hj)]
  simp only [wiresAt, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (M.lt j hj)]
  cases sw j <;> rfl

/-- The text's names at the wires' ends are words. -/
theorem wire_words {T : Tab} {D : Diagram} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true)
    (h : Legs T D) (hn' : ∀ n ∈ D.nodes, ∃ m, isWord m (T.ν n.id)) :
    ∀ i < T.W, (∃ m, isWord m (T.ν (T.pk i % 2 ^ T.K / (2 * T.P)))) ∧
      ∃ m, isWord m (T.ν (T.pk i / 2 ^ T.K / (2 * T.P))) := by
  have hwd := wired_of hc h
  have h := h.ends
  simp only [chkE, andK_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq] at h
  obtain ⟨h2, h4, -⟩ := h
  have hp : ∀ p ∈ ends D, ∃ m, isWord m (T.ν p.node) := fun p hp => by
    obtain ⟨n, hn, e, -⟩ := mem_legs.1 ((hwd.legs p).1 hp)
    rw [e]; exact hn' n hn
  intro i hi
  have hi' : i < D.wires.length := by omega
  obtain ⟨a, b, c, d⟩ := goD_ok _ _ h2 i hi'
  simp only [Nat.zero_add] at c d
  rw [c, d, pkey_node a, pkey_node b]
  have hm := List.getElem_mem hi'
  exact ⟨hp _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, by simp⟩)),
    hp _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, by simp⟩))⟩

/-! ## The ends of a text -/

/-- Before the node lines: nothing or `dim` and `count` lines, which give `ps`. -/
def Pre (ps : List (ℕ × ℕ)) (s : String) : Prop := ∃ l x, s = String.ofList l ∧ Lns ps l x {} ∧ x.flatMap param = ps ∧
  ∀ u ∈ x.flatMap names, u.1 = 4

theorem Pre.nil : Pre [] "" := ⟨[], [], rfl, ⟨fun _ => rfl, rfl, rfl⟩, rfl, by simp⟩

theorem Pre.of {ps : List (ℕ × ℕ)} {s : String} {l : List Char} (TT : List Tok) (hs : s = String.ofList l)
    (h : andK (decide (lexK l 0 0 0 = TT ++ [.p 10])) (andK (Nat.beq (l.getLastD 'a').toNat 10)
      (andK (decide ((lines TT).flatMap param = ps)) (decide (block ps (lines TT) = some {}) &&
        (decide (gaps l 0 = some 0) && ((lines TT).flatMap names).all fun u => decide (u.1 = 4))))) = true) :
    Pre ps s := by
  simp only [andK_eq, Bool.and_eq_true, decide_eq_true_eq, lexK_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hE : Ends l := by
    rcases List.eq_nil_or_concat l with rfl | ⟨m, a, rfl⟩
    · exact absurd h2 (by decide)
    · refine ⟨m, a, by simp, ?_⟩
      have h2 : a.toNat = 10 := by simpa using h2
      rw [h2]; rfl
  refine ⟨l, lines TT, hs, ⟨fun r => ?_, h4, h5⟩, h3,
    fun u hu => of_decide_eq_true (List.all_eq_true.1 h6 u hu)⟩
  rw [lex_app hE, h1, List.append_assoc, List.singleton_append, lines_app]

/-- After the wires: the boundary, by the lines `io`, and the scalar, which has the names `pz`. -/
noncomputable def chkZ (ps : List (ℕ × ℕ)) (ν : ℕ → ℕ) (D : Diagram) (sc : List Ex) (io : List Bool)
    (pz : List ℕ) (l : List Char) : Bool :=
  let ls := lines (lexK l 0 0 0)
  andK (decide (ls.flatMap param = [])) (decide (block ps ls =
    some { outs := D.outs.map (renP ν), ins := D.ins.map (renP ν), scalar := sc, io := io }) &&
    D.outs.all (·.out) && D.ins.all (!·.out) &&
    ((gaps l 0).isSome && decide (ls.flatMap names = pz.map (0, ·))))

def Post (ps : List (ℕ × ℕ)) (ν : ℕ → ℕ) (D : Diagram) (sc : List Ex) (io : List Bool) (pz : List ℕ) (s : String) :
    Prop := ∃ l, s = String.ofList l ∧ chkZ ps ν D sc io pz l = true

/-- The names of the node lines and of the scalar, with their uses. -/
def nameU (tb : ℕ → Tm) (np : List NP) (pz : List ℕ) : List (ℕ × ℕ) :=
  (np.flatMap (·.ts)).flatMap (fun i => namesT (tb i)) ++ pz.map (0, ·)

/-- Every name of `ps` is used, in one role, and none in a count. -/
def chkU (ps us : List (ℕ × ℕ)) : Bool :=
  ps.isEmpty || (us.all fun u => !Nat.beq u.1 3) && ps.all fun e => used us e.1 && role us e.1

theorem chkU_ok {ps A us : List (ℕ × ℕ)} (hA : ∀ u ∈ A, u.1 = 4) (h : chkU ps us = true) :
    ∀ e ∈ ps, used (A ++ us) e.1 = true ∧ role (A ++ us) e.1 = true := by
  intro e he
  have hne : ps.isEmpty = false := by cases ps <;> simp_all
  simp only [chkU, hne, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h3, h⟩ := h
  obtain ⟨hu, hr⟩ := h e he
  have k : ∀ i ≠ 4, (A.any fun u => Nat.beq u.1 i && Nat.beq u.2 e.1) = false := fun i hi =>
    List.any_eq_false.2 fun u hu => by
      have : Nat.beq u.1 i = false := by rw [← Bool.not_eq_true, Nat.beq_eq, hA u hu]; exact hi.symm
      simp [this]
  have k3 : (us.any fun u => Nat.beq u.1 3 && Nat.beq u.2 e.1) = false :=
    List.any_eq_false.2 fun u hu => by
      have := h3 u hu
      simp only [Bool.not_eq_true'] at this
      simp [this]
  refine ⟨?_, ?_⟩
  · unfold used at hu ⊢
    rw [List.any_append, hu, Bool.or_true]
  · unfold role at hr ⊢
    simp only [List.any_append, k 1 (by omega), k 2 (by omega), k 3 (by omega), k3,
      Bool.false_or, Bool.or_false, Bool.false_and, Bool.not_false, Bool.and_true] at hr ⊢
    exact hr

/-! ## The whole text -/

theorem toList_join (L : List String) : (String.join L).toList = L.flatMap String.toList := by
  have : ∀ (L : List String) (a : String), (L.foldl (· ++ ·) a).toList = a.toList ++ L.flatMap String.toList := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih => intro a; rw [List.foldl_cons, ih]; simp
  simpa [String.join] using this L ""

theorem forall_chars : ∀ {ss : List String} {ls : List (List Char)},
    List.Forall₂ (fun s l => s = String.ofList l) ss ls → ss.flatMap String.toList = ls.flatten
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.flatMap_cons, List.flatten_cons, forall_chars t, h, String.toList_ofList]

theorem lex_wire (r : List Char) : lex ("    wire ".toList ++ r) 0 0 0 =
    .w (code ['w', 'i', 'r', 'e']) (code ['w', 'i', 'r', 'e']) 0 :: lex r 0 0 0 := by
  rw [lex_app ⟨"    wire".toList, ' ', by decide, by decide⟩]
  rfl

theorem side_page {ps : List (ℕ × ℕ)} {T : Tab} {tb : ℕ → Tm} {wb : ℕ → Ws} {z : Ws} {D : Diagram}
    {E : Env} {s : ℂ} {sc : List Ex} {io : List Bool} {pz : List ℕ} {L : List (ℕ × ℕ)} {off : ℕ} (hc : D.check L off = true)
    (hS : ∀ i, TmOK ps (tb i)) (hE : ∀ i, TmE E (tb i))
    (hwb : ∀ i, (wb i).a.lx [.p 45, .p 45] = true ∧ (wb i).b.lx [.p 44] = true)
    (hz : z.a.lx [.p 45, .p 45] = true ∧ z.b.lx [.p 10] = true)
    (hL : Legs T D)
    {np : List NP} {ss : List String} (hN : goNP T.ν tb np D.nodes = true)
    (hs : List.Forall₂ (fun s (p : NP) => Pc s p.N) ss np)
    {wp : List WP} {Nz : ℕ} {sw : List String} {sz : String}
    (hW : goWP T.ν T.pk T.π T.ρ T.s T.P T.K T.W wb z Nz wp 0 = true)
    (hw : List.Forall₂ (fun s (p : WP) => Pc s p.N) sw wp) (hsz : Pc sz Nz)
    {a b : String} (ha : Pre ps a) (hb : Post ps T.ν D sc io pz b) (hu : chkU ps (nameU tb np pz) = true)
    (hps : (ps.map (·.1)).Nodup) (hsl : sc.length ≤ 1)
    (hio : io.Nodup ∧ (true ∈ io ∨ D.outs = []) ∧ (false ∈ io ∨ D.ins = []))
    (hsc : totL sc [] = s) :
    Side false false D.outs.length (String.join (a :: (ss ++ "    wire " :: ((sw ++ [sz]) ++ [b])))) E s D := by
  obtain ⟨q, ls, x, n1, n2, n3, n4, n5, n6⟩ := goNP_ok hS np D.nodes ss hN hs
  have hwd := wire_words hc hL fun n hn => by
    rw [n1] at hn
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
    obtain ⟨nl, h⟩ := n2 y hy
    exact ⟨nl, h.1⟩
  obtain ⟨ws, lw, TT, w1, w2, w3, ⟨g0, s0, n0, T', w4⟩, w5, w6, w7⟩ := goWP_ok hwd hwb hz hsz wp sw 0 hW hw
  obtain ⟨la, xa, a1, a2, a3, a4⟩ := ha
  obtain ⟨lb, b1, b2⟩ := hb
  simp only [chkZ, andK_eq, Bool.and_eq_true, decide_eq_true_eq, lexK_eq] at b2
  obtain ⟨b2, ⟨⟨b3, bo⟩, bi⟩, b4, b5⟩ := b2
  let W : List Tok := .w (code ['w', 'i', 'r', 'e']) (code ['w', 'i', 'r', 'e']) 0 :: TT
  let S0 : Src := {
    nodes := (srcN T.ν tb q).nodes, phases := (srcN T.ν tb q).phases, wires := ws,
    outs := D.outs.map (renP T.ν), ins := D.ins.map (renP T.ν), scalar := sc, io := io,
    dims := (srcN T.ν tb q).dims }
  have hread : read (String.join (a :: (ss ++ "    wire " :: ((sw ++ [sz]) ++ [b])))) = S0.fin := by
    have e1 : (String.join (a :: (ss ++ "    wire " :: ((sw ++ [sz]) ++ [b])))).toList =
        la ++ (ls.flatten ++ ("    wire ".toList ++ (lw.flatten ++ lb))) := by
      rw [toList_join, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_append, forall_chars n3, forall_chars w1, a1, b1]
      simp [String.toList_ofList]
    have hno : .p 10 ∉ W := by simpa [W] using w3
    have e2 : lines (lex (la ++ (ls.flatten ++ ("    wire ".toList ++ (lw.flatten ++ lb)))) 0 0 0) =
        xa ++ (x ++ ([W] ++ lines (lex lb 0 0 0))) := by
      rw [a2.lex, n4.lex, lex_wire, w2]
      have : ∀ r, lines (Tok.w (code ['w', 'i', 'r', 'e']) (code ['w', 'i', 'r', 'e']) 0 ::
          (TT ++ .p 10 :: r)) = [W] ++ lines r := fun r => by
        rw [← lines_one W hno, ← lines_app]; rfl
      rw [this]
    have hpW : [W].flatMap param = [] := by simp only [W, w4]; rfl
    have hbW : block ps [W] = some { wires := ws } := by
      have : line ps W = some { wires := ws } := by
        have : line ps W = (wires TT).map fun ws => { wires := ws } := by
          simp only [W, w4]; rfl
        rw [this, w5]; rfl
      simp [block, this, app_nil]
    rw [read_eq]
    unfold readL readC
    simp only [e1, e2, List.nil_append]
    rw [params_app, params_app, params_app, a3, n5, hpW, b2]
    simp only [List.append_nil]
    have hcl : clear (la ++ (ls.flatten ++ ("    wire ".toList ++ (lw.flatten ++ lb))))
        (xa ++ (x ++ ([W] ++ lines (lex lb 0 0 0)))) ps ps = true := by
      have hnW : names W = [] := by simp only [W, w4]; rfl
      have hU : (xa ++ (x ++ ([W] ++ lines (lex lb 0 0 0)))).flatMap names =
          xa.flatMap names ++ nameU tb np pz := by
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, n6, b5,
          List.flatMap_cons, hnW]
        rfl
      have hg : (gaps (la ++ (ls.flatten ++ ("    wire ".toList ++ (lw.flatten ++ lb)))) 0).isSome := by
        rw [gaps_app, a2.gap, Option.bind_some, gaps_app, n4.gap, Option.bind_some, gaps_app,
          show gaps "    wire ".toList 0 = some 4 by decide +kernel, Option.bind_some, gaps_app, w7]
        exact b4
      have hst : (xa ++ (x ++ ([W] ++ lines (lex lb 0 0 0)))).any stated = true := by
        have : stated W = true := by simp only [W, w4, stated]; decide +kernel
        simp only [List.any_append, List.any_cons, this, Bool.true_or, Bool.or_true]
      have hk := chkU_ok a4 hu
      simp only [clear, hU, hg, hst, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun e he => (hk e he).1, fun e he => (hk e he).2⟩
    rw [if_pos ⟨hps, hcl⟩]
    rw [block_app ps _ _ _ _ a2.blk (block_app ps _ _ _ _ n4.blk (block_app ps _ _ _ _ hbW b3))]
    simp [S0, Src.app, srcN]
  obtain ⟨nid, ninc, npos, -, -⟩ := id hL
  have hinc : q.Pairwise fun a b => T.ν a.1.id ≠ T.ν b.1.id := by
    rwa [n1, List.pairwise_map] at ninc
  let N : List DNode := q.map fun x => { (tb x.2).node (T.ν x.1.id) with id := x.1.id }
  let S : Src := {
    nodes := N, phases := (srcN T.ν tb q).phases, wires := wiresAt D T.π T.s,
    outs := D.outs, ins := D.ins, scalar := sc, io := io, dims := (srcN T.ν tb q).dims }
  have hall : ∀ (S' : Src), S'.phases = (srcN T.ν tb q).phases → ∀ y ∈ q, ∀ ν' : ℕ → ℕ, ∀ g,
      g = ν' y.1.id → NodeR ν' S'.env E { (tb y.2).node (T.ν y.1.id) with id := g } y.1 := by
    intro S' hS' y hy ν' g hg
    obtain ⟨nl, -, e, -⟩ := n2 y hy
    have hlk : S'.phases.lookup (T.ν y.1.id) = (tb y.2).es := by rw [hS']; exact lookup_yes q hinc y hy
    have h0 : S'.phases.lookup 0 = none := by
      rw [hS']
      refine lookup_no q 0 fun u hu => ?_
      have := npos u.1 (by rw [n1]; exact List.mem_map_of_mem hu)
      omega
    have k := hE y.2
    have ekind : y.1.kind = (tb y.2).n.kind := by rw [e]
    have edim : y.1.dim = (tb y.2).n.dim := by rw [e]
    have eph : y.1.ph = (tb y.2).n.ph := by rw [e]
    have hmap : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.map S'.env.dimv = l := fun l h =>
      (List.map_congr_left fun x hx => env_dimv S' x (h x hx)).trans (List.map_id' l)
    refine ⟨hg, k.kind.trans ekind.symm, ?_, ?_, ?_, ?_⟩
    · rw [edim]; exact (env_dimv S' _ k.pos.1).trans k.dim
    · rw [show y.1.outs = (tb y.2).n.outs by rw [e]]; exact (hmap _ k.pos.2.1).trans k.outs
    · rw [show y.1.ins = (tb y.2).n.ins by rw [e]]; exact (hmap _ k.pos.2.2).trans k.ins
    · have kp := k.ph
      unfold TPh at kp
      unfold PhR
      rw [ekind, edim, eph]
      have hzx : ((tb y.2).es = none → (tb y.2).m.ph = 0) → ∀ j,
          S'.env.phase ((tb y.2).node (T.ν y.1.id)).ph j = phaseAt ((tb y.2).es.getD []) j := fun h j => by
        unfold Tm.node
        cases he : (tb y.2).es with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false, h he]
          show phaseAt ((S'.phases.lookup 0).getD []) j = _
          rw [h0]
        | some es =>
          simp only [Option.isSome_some, ite_true]
          show (if 4 * T.ν y.1.id % 4 = 0 then phaseAt ((S'.phases.lookup (4 * T.ν y.1.id / 4)).getD []) j
            else _) = _
          rw [if_pos (by omega), show 4 * T.ν y.1.id / 4 = T.ν y.1.id by omega, hlk, he]
      generalize (tb y.2).n.kind = kd at kp
      cases kd <;> simp only at kp ⊢
      case Z => intro j hj; rw [hzx kp.1]; exact kp.2 j hj
      case X => intro j hj; rw [hzx kp.1]; exact kp.2 j hj
      all_goals
        rw [kp.2.1, show ((tb y.2).node (T.ν y.1.id)).ph = (tb y.2).m.ph by simp [Tm.node, kp.1]]
        exact env_dimv S' _ kp.2.2
  have hF : ∀ (S' : Src) (ν' g : ℕ → ℕ), S'.phases = (srcN T.ν tb q).phases →
      (∀ i, g i = ν' i) → List.Forall₂ (NodeR ν' S'.env E)
        (q.map fun x => { (tb x.2).node (T.ν x.1.id) with id := g x.1.id }) D.nodes := by
    intro S' ν' g hS' hg
    rw [n1]
    have : ∀ r : List (DNode × ℕ), (∀ y ∈ r, y ∈ q) → List.Forall₂ (NodeR ν' S'.env E)
        (r.map fun x => { (tb x.2).node (T.ν x.1.id) with id := g x.1.id }) (r.map Prod.fst) := by
      intro r
      induction r with
      | nil => exact fun _ => .nil
      | cons y r ih =>
        exact fun h => .cons (hall S' hS' y (h y List.mem_cons_self) ν' _ (hg _))
          (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact this q fun _ h => h
  have M0 : Matches S0.env S0.dia E D T.ν T.π T.s :=
    matches_of hc (hF S0 T.ν T.ν rfl fun _ => rfl) hL w6 rfl rfl
  have M : Matches S.env S.dia E D id T.π T.s := M0.places (hF S id id rfl fun _ => rfl)
  have hnl : N.length = D.nodes.length := by simp [N, n1]
  have hids : N.map (·.id) = List.range N.length := by
    rw [hnl, List.range_eq_range', ← nid, n1]
    simp [N, Function.comp_def]
  have hlt : ∀ p ∈ ends D, p.node < N.length := fun p hp => by
    obtain ⟨n, hn, e, -⟩ := mem_legs.1 ((M.wired.legs p).1 hp)
    have : n.id ∈ D.nodes.map (·.id) := List.mem_map_of_mem hn
    rw [nid, List.mem_range'_1] at this
    omega
  have hinj : ∀ i < N.length, ∀ j < N.length, T.ν i = T.ν j → i = j := by
    intro i hi j hj h
    have hm : ∀ i < N.length, ∃ n ∈ D.nodes, n.id = i := fun i hi => by
      have : i ∈ D.nodes.map (·.id) := by rw [nid, List.mem_range'_1]; omega
      simpa using this
    obtain ⟨a, ha, rfl⟩ := hm i hi
    obtain ⟨b, hb, rfl⟩ := hm j hj
    exact M0.inj a ha b hb h
  have hen : ∀ p, p ∈ ends S.dia ↔ p ∈ ends D := fun p => by
    rw [M.ends_perm.mem_iff, show (renP id : Port → Port) = id from rfl, List.map_id]
  have honce := M.once
  have hfin : S0.fin = some S := by
    have hS0 : S0 = S.ren T.ν := by
      have hw0 : ws = (wiresAt D T.π T.s).map fun w => (renP T.ν w.1, renP T.ν w.2) := M0.wires_ren
      have hn0 : (srcN T.ν tb q).nodes = N.map fun n => { n with id := T.ν n.id } := by
        simp only [srcN, N, List.map_map]
        rfl
      simp only [S0, S, Src.ren, hw0, hn0]
    rw [hS0]
    refine fin_ren (fun n hn => ?_) hids hinj rfl rfl rfl hio (fun n hn o p hp => ?_) hsl (fun w hw => ?_)
      (fun p hp => hlt p (List.mem_append_left _ (List.mem_append_left _ hp)))
      (fun p hp => hlt p (List.mem_append_left _ (List.mem_append_right _ hp))) (fun n hn hG => ?_)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
      obtain ⟨nl, -, -, e⟩ := n2 y hy
      simp [named, e]
    · refine honce.mem_iff.2 (List.mem_flatMap.2 ⟨n, hn, ?_⟩)
      cases o
      · exact List.mem_append_right _ (by simpa [legsOn] using hp)
      · exact List.mem_append_left _ (by simpa [legsOn] using hp)
    · have h : ∀ p ∈ [w.1, w.2], p ∈ ends S.dia := fun p hp =>
        List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, hp⟩)
      exact ⟨hlt _ ((hen _).1 (h _ (by simp))), hlt _ ((hen _).1 (h _ (by simp)))⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
      have := (hall S rfl y hy id _ rfl)
      have kp := this.ph
      have kk := this.kind
      unfold PhR at kp
      rw [← kk, hG] at kp
      exact kp
  have hwd' : ∀ w ∈ D.wires, D.portDim w.1 = D.portDim w.2 := fun w hw => by
    simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.2 w hw
  have hgood : ∀ w ∈ S.wires, S.env.dimv (S.dia.portDim w.1) = S.env.dimv (S.dia.portDim w.2) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    have hl := M.lt j (M.len ▸ hj)
    have hm := List.getElem_mem hl
    have he : ∀ p ∈ [(D.wires[T.π j]).1, (D.wires[T.π j]).2], p ∈ ends D := fun p hp =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, hp⟩)
    have e1 := M.portDim (he (D.wires[T.π j]).1 (by simp))
    have e2 := M.portDim (he (D.wires[T.π j]).2 (by simp))
    have e3 := congrArg E.dimv (hwd' _ hm)
    have e := M.wire j hj hl
    rw [show S.wires[j] = _ from e]
    cases T.s j
    · exact e1.trans (e3.trans e2.symm)
    · exact e2.trans (e3.symm.trans e1.symm)
  refine ⟨S, S.dia, hread.trans hfin, ?_, ⟨hgood, fun p hp => List.all_eq_true.1 bo p hp,
    fun p hp => by simpa using List.all_eq_true.1 bi p hp, rfl⟩, ?_, show S.flat = _ from if_pos rfl, M.placed, rfl, ?_, ?_,
    fun σ _ => ?_⟩
  · refine honce.trans (List.Perm.of_eq ?_)
    simp only [legsOn, if_true, if_false, Bool.false_eq_true]
    rfl
  · refine List.any_eq_false.2 fun n hn hG => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
    have := (hall S rfl y hy id _ rfl)
    have kp := this.ph
    have kk := this.kind
    unfold PhR at kp
    rw [← kk, of_decide_eq_true hG] at kp
    exact kp
  · unfold Diagram.bdims
    rw [M.bnd, List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => M.portDim (List.mem_append_left _ hp)
  · rw [← hsc]
    simp [Src.upt, Src.tot, totL, S]
  · refine M.eval (fun w hw => ?_) σ
    simp only [Diagram.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.2 w hw

end ArchytasZX.Read

namespace ArchytasZX.Read

/-- Entry `i` of `L`, `d` past its end. -/
noncomputable def sel {α : Type} (d : α) (L : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) L

theorem sel_all {α : Type} {p : α → Prop} {d : α} (hd : p d) :
    ∀ (L : List α), (∀ x ∈ L, p x) → ∀ i, p (sel d L i)
  | [], _, _ => hd
  | x :: _, h, 0 => h x List.mem_cons_self
  | _ :: L, h, i + 1 => sel_all hd L (fun y hy => h y (List.mem_cons_of_mem _ hy)) i

theorem rt_root {n a : ℕ} (h : a * a = n) : rt n = (a : ℂ) := by
  subst h
  unfold rt
  rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg a)]
  simp

end ArchytasZX.Read
