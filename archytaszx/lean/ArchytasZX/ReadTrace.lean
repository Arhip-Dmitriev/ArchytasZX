/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.StdExpand
import ArchytasZX.Weights

/-!
# Discards as wires left open

A diagram with discards is the diagram `A` with each discarded wire left open, its open ends listed in
`env` behind the other slots. `traced` is its value at the counts `ks`: the sum, over one value for each
copy of each open end, of the entry of `A` times the conjugate of its entry at the second slot values.
`Doubled` relates `A` to a diagram that holds `A`, its conjugate, and a Z spider at each discard, and
`evalD_doubled` proves that this diagram has the value `traced` at every count.
-/

namespace ArchytasZX

open Finset

namespace Diagram

variable (A : Diagram) (E : Env) (ks : ℕ → ℕ)

/-- The entry of `A` at the counts `ks`, copy `t` of slot `i` at the value `v i t`. -/
noncomputable def openEntry (v : ℕ → List ℕ → ℕ) : ℂ :=
  (A.expandK ks).eval E fun p => v ((A.SL ks).getD p (0, [])).1 ((A.SL ks).getD p (0, [])).2

/-- One index for each copy of each open end in `env`. -/
abbrev EnvCopy (env : List Port) : Type := Σ j : Fin env.length, Copies ks (A.legChain env[j])

/-- The slot values `s` below slot `k`, the values `e` of the open ends from there on. -/
def join (env : List Port) (k : ℕ) (s : ℕ → List ℕ → ℕ) {b : A.EnvCopy ks env → ℕ}
    (e : (q : A.EnvCopy ks env) → Fin (b q)) (i : ℕ) (t : List ℕ) : ℕ :=
  if i < k then s i t else
    if h : ∃ hj : i - k < env.length, t ∈ cidx ks (A.legChain env[i - k]) then
      e ⟨⟨i - k, h.1⟩, ⟨t, h.2⟩⟩ else 0

/-- The value of `A`, the ends `env` behind slot `k` traced out, at the slot values `s` and `s'`. -/
noncomputable def traced (env : List Port) (k : ℕ) (s s' : ℕ → List ℕ → ℕ) : ℂ :=
  ∑ e : (q : A.EnvCopy ks env) → Fin (E.dimv (A.portDim env[q.1])),
    A.openEntry E ks (A.join ks env k s e) * (starRingEnd ℂ) (A.openEntry E ks (A.join ks env k s' e))

variable {A E ks}

theorem entry_evalD (hW : WF A) (v : ℕ → List ℕ → ℕ)
    (hv : ∀ i (hi : i < A.bnd.length), ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      v i t < E.dimv (A.portDim A.bnd[i])) : A.openEntry E E.mult v = A.evalD E E.mult v := by
  unfold openEntry
  have hlen : (A.expandK E.mult).bnd.length = (A.SL E.mult).length := by
    simpa [bdims] using congrArg List.length (bdims_expandK hW E.mult)
  rw [eval_expandK_evalD hW E _ ?_]
  · refine evalD_slots hW E E.mult _ _ fun i hi t ht => ?_
    have hx : (i, t) ∈ A.SL E.mult := (SL_perm E.mult).mem_iff.2 ((mem_SDom A _ _).2 ⟨hi, ht⟩)
    have hk := List.idxOf_lt_length_of_mem hx
    simp only [readK]
    rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk]
  · intro p hp
    have hp' : p < (A.SL E.mult).length := hlen ▸ hp
    obtain ⟨hi, ht⟩ := (mem_SDom A _ _).1 ((SL_perm E.mult).mem_iff.1 (List.getElem_mem hp'))
    have e1 : ((A.SL E.mult).map fun x => A.portDim (A.bnd.getD x.1 Port.dflt)).getD p 0 =
        A.portDim A.bnd[(A.SL E.mult)[p].1] := by
      rw [List.getD_eq_getElem ((A.SL E.mult).map _) _ (by simpa using hp'), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    beta_reduce
    rw [bdims_expandK hW]
    refine lt_of_lt_of_eq ?_ (congrArg E.dimv e1).symm
    rw [List.getD_eq_getElem _ _ hp']
    exact hv _ hi _ ht

/-! ## Sums and products -/

theorem prod_sum_pi {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℕ} (f : (i : ι) → Fin (b i) → ℂ) :
    ∑ x : (i : ι) → Fin (b i), ∏ i, f i (x i) = ∏ i, ∑ v, f i v := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- One index for each copy of each node in `ns`. -/
abbrev NodeCopy (A : Diagram) (ks : ℕ → ℕ) (ns : List DNode) : Type :=
  Σ j : Fin ns.length, Copies ks (A.nodeChain ns[j].id)

theorem prod_nodes_as (A B : Diagram) (ks : ℕ → ℕ) (ns : List DNode) (c : DNode → DNode)
    (f g : DNode → List ℕ → ℂ) (h : ∀ n ∈ ns, B.nodeChain (c n).id = A.nodeChain n.id ∧
      ∀ t ∈ cidx ks (A.nodeChain n.id), f (c n) t = g n t) :
    ((ns.map c).map fun n => ((cidx ks (B.nodeChain n.id)).map (f n)).prod).prod =
      ∏ q : A.NodeCopy ks ns, g ns[q.1] q.2.1 := by
  have : (ns.map c).map (fun n => ((cidx ks (B.nodeChain n.id)).map (f n)).prod) =
      ns.map fun n => ((cidx ks (A.nodeChain n.id)).map (g n)).prod := by
    rw [List.map_map]
    refine List.map_congr_left fun n hn => ?_
    simp only [Function.comp, (h n hn).1]
    congr 1
    exact List.map_congr_left fun t ht => (h n hn).2 t ht
  rw [this, prod_map_fin, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun n _ => prod_map_copies ks _ _

/-- Three Fourier entries in a row are one conjugate entry. -/
theorem fou_three (d o i : ℕ) (ho : o < d) (hi : i < d) :
    ∑ a : Fin d, ∑ b : Fin d, fou d a i * fou d b a * fou d o b = (starRingEnd ℂ) (fou d o i) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin d, fou d a i * fou d b a * fou d o b) d]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((fou_cube d (by omega) i o hi ho).trans (by rw [fou_symm]))
  rw [Fin.sum_univ_eq_sum_range (fun b => fou d a i * fou d b a * fou d o b) d]
  exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

theorem tZ_pair (d : ℕ) (φ : ℕ → ℝ) (x y : ℕ) (hx : x < d) :
    tZ d φ [x, y] = if y = x then ex (φ x) else 0 := by
  unfold tZ
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.2 hx) h

/-- The two ends of a discard, summed over the value of the wire left open. -/
theorem trace_Z (d : ℕ) (φ : ℕ → ℝ) (h0 : ∀ j, ex (φ j) = 1) (x y : ℕ) (hx : x < d) :
    ∑ v : Fin d, tZ d φ [v, x] * (starRingEnd ℂ) (tZ d φ [v, y]) = tZ d φ [x, y] := by
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin d)]
  · simp only
    rw [tZ_pair d φ x x hx, tZ_pair d φ x y hx, h0, if_pos rfl]
    split_ifs <;> simp
  · intro b _ hb
    rw [tZ_pair d φ b x b.2, if_neg fun h => hb (Fin.ext h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## The doubled diagram -/

/-- The node of role `r` for the node `n`: the node itself, its conjugate, two further `F`. -/
def role (c : ℕ → ℕ → ℕ) (r : ℕ) (n : DNode) : DNode := { n with id := c r n.id }

/-- The conjugate of the node `n`, `cp` its phase index. -/
def conjN (c : ℕ → ℕ → ℕ) (cp : DNode → ℕ) (n : DNode) : DNode := { n with id := c 1 n.id, ph := cp n }

/-- The Z spider that joins the two ends at the discard `n`. -/
def capN (c : ℕ → ℕ → ℕ) (n : DNode) : DNode := ⟨c 0 n.id, .Z, n.dim, 0, [], [n.dim, n.dim]⟩

/-- Whether the node `x` is in `ns`. -/
def among (ns : List DNode) (x : ℕ) : Bool := ns.any fun n => Nat.beq n.id x

/-- The port `p` in the diagram (`r = 0`) and in its conjugate (`r = 1`). -/
def twin (c : ℕ → ℕ → ℕ) (Fs Gs : List DNode) (r : ℕ) (p : Port) : Port :=
  if among Gs p.node then ⟨c 0 p.node, false, r⟩
  else if (Nat.beq r 1 && p.out && among Fs p.node) = true then ⟨c 3 p.node, true, 0⟩
  else ⟨c r p.node, p.out, p.pos⟩

/-- The slot of the doubled diagram for slot `i` of side `r`, `a` outputs among `k` slots. -/
def slotOf (a k r i : ℕ) : ℕ := if i < a then i + r * a else i + a + r * (k - a)

/-- The slot values `s` and `s'` side by side: outputs, conjugate outputs, inputs, conjugate inputs. -/
def beside (a k : ℕ) (s s' : ℕ → List ℕ → ℕ) (i : ℕ) : List ℕ → ℕ :=
  if i < a then s i else if i < 2 * a then s' (i - a) else if i < a + k then s (i - a) else s' (i - k)

/-- `DD` is `A` doubled: `Fs` its Fourier nodes, `Gs` its discards as spiders with an open output, `Os`
the others; `c` names the copies of the nodes, `cp` gives the phase index of a conjugate. -/
structure Doubled (A DD : Diagram) (a k : ℕ) (env : List Port) (Os Fs Gs : List DNode)
    (c : ℕ → ℕ → ℕ) (cp : DNode → ℕ) : Prop where
  nodes : A.nodes.Perm (Os ++ (Fs ++ Gs))
  envs : env = Gs.map fun n => ⟨n.id, true, 0⟩
  bnd : A.bnd.drop k = env
  ak : a ≤ k
  klen : k ≤ A.bnd.length
  kO : ∀ n ∈ Os, among Fs n.id = false ∧ among Gs n.id = false
  kF : ∀ n ∈ Fs, among Gs n.id = false ∧ n.kind = .F ∧ n.outs = [n.dim] ∧ n.ins = [n.dim]
  kG : ∀ n ∈ Gs, n.kind = .Z ∧ n.outs = [n.dim] ∧ n.ins = [n.dim] ∧ n.ph = 0
  tl : ∀ n ∈ Fs ++ Gs, ∀ o, A.tail ⟨n.id, o, 0⟩ = []
  dnodes : DD.nodes.Perm (Os.map (role c 0) ++ (Os.map (conjN c cp) ++ (Fs.map (role c 0) ++
    (Fs.map (role c 1) ++ (Fs.map (role c 2) ++ (Fs.map (role c 3) ++ Gs.map (capN c)))))))
  dwires : DD.wires.Perm (A.wires.map (fun w => (twin c Fs Gs 0 w.1, twin c Fs Gs 0 w.2)) ++
    (A.wires.map (fun w => (twin c Fs Gs 1 w.1, twin c Fs Gs 1 w.2)) ++
    (Fs.map (fun n => (⟨c 1 n.id, true, 0⟩, ⟨c 2 n.id, false, 0⟩)) ++
      Fs.map (fun n => (⟨c 2 n.id, true, 0⟩, ⟨c 3 n.id, false, 0⟩)))))
  ch0 : ∀ n ∈ A.nodes, DD.nodeChain (c 0 n.id) = A.nodeChain n.id
  ch1 : ∀ n ∈ Os ++ Fs, DD.nodeChain (c 1 n.id) = A.nodeChain n.id
  ch2 : ∀ n ∈ Fs, DD.nodeChain (c 2 n.id) = A.nodeChain n.id ∧ DD.nodeChain (c 3 n.id) = A.nodeChain n.id
  legs : ∀ p ∈ A.legs, p ∉ env → ∀ r ∈ [0, 1], DD.tail (twin c Fs Gs r p) = A.tail p ∧
    DD.legChain (twin c Fs Gs r p) = A.legChain p ∧ DD.portDim (twin c Fs Gs r p) = A.portDim p
  inner : ∀ n ∈ Fs, DD.tail ⟨c 1 n.id, true, 0⟩ = [] ∧ DD.tail ⟨c 2 n.id, false, 0⟩ = [] ∧
    DD.tail ⟨c 2 n.id, true, 0⟩ = [] ∧ DD.tail ⟨c 3 n.id, false, 0⟩ = [] ∧
    DD.portDim ⟨c 1 n.id, true, 0⟩ = n.dim ∧ DD.portDim ⟨c 2 n.id, true, 0⟩ = n.dim
  slot : ∀ r ∈ [0, 1], ∀ i < k, DD.bnd[slotOf a k r i]? = some (twin c Fs Gs r (A.bnd.getD i Port.dflt))
  blen : DD.bnd.length = 2 * k

theorem beside_slot {a k : ℕ} (hak : a ≤ k) (s s' : ℕ → List ℕ → ℕ) {i : ℕ} (hi : i < k) :
    beside a k s s' (slotOf a k 0 i) = s i ∧ beside a k s s' (slotOf a k 1 i) = s' i := by
  unfold beside slotOf
  constructor
  · by_cases h : i < a
    · simp [h]
    · simp only [h, if_false, Nat.zero_mul, Nat.add_zero]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
  · by_cases h : i < a
    · simp only [h, if_true, Nat.one_mul]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    · simp only [h, if_false, Nat.one_mul]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1
      omega


/-! ## Port values -/

/-- The value of copy `t` of the port `p` for the slot values `s` below slot `k` and the wire values
`x`. -/
def seen (A : Diagram) {ks : ℕ → ℕ} (k : ℕ) (s : ℕ → List ℕ → ℕ) {b : A.WireCopy ks → ℕ}
    (x : (w : A.WireCopy ks) → Fin (b w)) : Port → List ℕ → ℕ :=
  A.copyVal (fun i t => if i < k then s i t else 0) (A.wireVals x)

section

variable {DD : Diagram} {a k : ℕ} {env : List Port} {Os Fs Gs : List DNode} {c : ℕ → ℕ → ℕ}
  {cp : DNode → ℕ}

theorem mem_among {ns : List DNode} {n : DNode} (h : n ∈ ns) : among ns n.id = true :=
  List.any_eq_true.2 ⟨n, h, Nat.beq_refl _⟩

theorem Doubled.not_env (H : Doubled A DD a k env Os Fs Gs c cp) {p : Port}
    (h : among Gs p.node = false ∨ p.out = false) : p ∉ env := by
  rw [H.envs]
  intro hp
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
  rcases h with h | h
  · rw [mem_among hn] at h; simp at h
  · simp at h

theorem Doubled.wire_env (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) {w : Port × Port}
    (hw : w ∈ A.wires) : w.1 ∉ env ∧ w.2 ∉ env := by
  obtain ⟨h1, h2, -, -⟩ := wire_not_bnd hW hw
  rw [← H.bnd]
  exact ⟨fun h => h1 (List.mem_of_mem_drop h), fun h => h2 (List.mem_of_mem_drop h)⟩

/-- The three places of a leg that is no open end. -/
theorem Doubled.place (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) {p : Port}
    (hp : p ∈ A.legs) (he : p ∉ env) :
    (∃ (j : ℕ) (hj : j < A.wires.length), A.wires[j].1 = p) ∨
    (∃ (j : ℕ) (hj : j < A.wires.length), A.wires[j].2 = p) ∨
    ∃ (i : ℕ) (hi : i < A.bnd.length), i < k ∧ A.bnd[i] = p := by
  rcases List.mem_append.1 (hW.perm.symm.subset hp) with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    exact .inl ⟨j, hj, rfl⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    exact .inr (.inl ⟨j, hj, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
    refine .inr (.inr ⟨i, hi, ?_, rfl⟩)
    by_contra hk
    refine he (H.bnd ▸ List.mem_iff_getElem.2 ⟨i - k, by simp; omega, ?_⟩)
    simp only [List.getElem_drop]
    congr 1
    omega

theorem ends_nodup (hW : WF A) :
    (A.wires.map (·.1) ++ A.wires.map (·.2)).Nodup ∧ A.bnd.Nodup := by
  have hall := hW.perm.nodup_iff.2 (legs_nodup_of A hW.ids)
  refine ⟨?_, (List.nodup_append.1 (List.nodup_append.1 hall).2.1).2.1⟩
  rw [← List.append_assoc] at hall
  exact (List.nodup_append.1 hall).1

theorem copyVal_wire (hW : WF A) (σ : ℕ → List ℕ → ℕ) {b : A.WireCopy ks → ℕ}
    (x : (w : A.WireCopy ks) → Fin (b w)) {j : ℕ} (hj : j < A.wires.length) {p : Port}
    (hp : A.wires[j].1 = p ∨ A.wires[j].2 = p) {t : List ℕ}
    (ht : t ∈ cidx ks (A.legChain A.wires[j].1)) :
    A.copyVal σ (A.wireVals x) p t = x ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := by
  have hw := List.getElem_mem hj
  have hb : p ∉ A.bnd := by
    rcases hp with rfl | rfl
    exacts [(wire_not_bnd hW hw).1, (wire_not_bnd hW hw).2.1]
  unfold copyVal
  rw [value_wire A (ends_nodup hW).1 hb _ _ j hj hp, wireVals_at x j hj t ht]

theorem copyVal_bnd (hW : WF A) (σ : ℕ → List ℕ → ℕ) {b : A.WireCopy ks → ℕ}
    (x : (w : A.WireCopy ks) → Fin (b w)) {i : ℕ} (hi : i < A.bnd.length) (t : List ℕ) :
    A.copyVal σ (A.wireVals x) A.bnd[i] t = σ i t := by
  unfold copyVal
  rw [value_bnd A (ends_nodup hW).2 _ _ i hi]

theorem chain_snd (hW : WF A) {j : ℕ} (hj : j < A.wires.length) :
    A.legChain A.wires[j].2 = A.legChain A.wires[j].1 := (legChain_wire hW (List.getElem_mem hj)).symm

theorem Doubled.seen_eq (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (s σ : ℕ → List ℕ → ℕ)
    (hs : ∀ i < k, ∀ t, σ i t = s i t) {b : A.WireCopy ks → ℕ} (x : (w : A.WireCopy ks) → Fin (b w))
    {p : Port} (hp : p ∈ A.legs) (he : p ∉ env) {t : List ℕ} (ht : t ∈ cidx ks (A.legChain p)) :
    A.copyVal σ (A.wireVals x) p t = A.seen k s x p t := by
  unfold seen
  rcases H.place hW hp he with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, hk, rfl⟩
  · rw [copyVal_wire hW _ x hj (.inl rfl) ht, copyVal_wire hW _ x hj (.inl rfl) ht]
  · rw [chain_snd hW hj] at ht
    rw [copyVal_wire hW _ x hj (.inr rfl) ht, copyVal_wire hW _ x hj (.inr rfl) ht]
  · rw [copyVal_bnd hW, copyVal_bnd hW, if_pos hk, hs i hk]

theorem Doubled.seen_lt (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (s : ℕ → List ℕ → ℕ)
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (x : (w : A.WireCopy ks) → Fin (E.dimv (A.wireDim w.1)))
    {p : Port} (hp : p ∈ A.legs) (he : p ∉ env) {t : List ℕ} (ht : t ∈ cidx ks (A.legChain p)) :
    A.seen k s x p t < E.dimv (A.portDim p) := by
  have hdim : ∀ j (hj : j < A.wires.length), A.wireDim j = A.portDim A.wires[j].1 := fun j hj => by
    simp [wireDim, List.getElem?_eq_getElem hj]
  unfold seen
  rcases H.place hW hp he with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, hk, rfl⟩
  · rw [copyVal_wire hW _ x hj (.inl rfl) ht, ← hdim j hj]
    exact (x _).2
  · rw [chain_snd hW hj] at ht
    rw [copyVal_wire hW _ x hj (.inr rfl) ht, ← hW.wdim _ (List.getElem_mem hj), ← hdim j hj]
    exact (x _).2
  · rw [copyVal_bnd hW, if_pos hk]
    exact hs i hi hk t ht

theorem Doubled.twin_wire (H : Doubled A DD a k env Os Fs Gs c cp) {r : ℕ} (hr : r ∈ [0, 1])
    {w : Port × Port} (hw : w ∈ A.wires) : (twin c Fs Gs r w.1, twin c Fs Gs r w.2) ∈ DD.wires := by
  refine H.dwires.mem_iff.2 ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (List.mem_map.2 ⟨w, hw, rfl⟩)
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨w, hw, rfl⟩))

/-- The pinned digits of the doubled diagram on side `r` are the port values of `A`. -/
theorem Doubled.pv_twin (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (hD : WF DD) {r : ℕ}
    (hr : r ∈ [0, 1]) (s : ℕ → List ℕ → ℕ) {b : A.WireCopy ks → ℕ}
    (x : (w : A.WireCopy ks) → Fin (b w)) (τ : ℕ → ℕ)
    (hx : ∀ w : A.WireCopy ks, τ (dlab (twin c Fs Gs r A.wires[w.1].1) w.2.1) = x w)
    (hs : ∀ i < k, ∀ t, τ (slab (slotOf a k r i) t) = s i t) {p : Port} (hp : p ∈ A.legs)
    (he : p ∉ env) {t : List ℕ} (ht : t ∈ cidx ks (A.legChain p)) :
    DD.pv ks τ (dlab (twin c Fs Gs r p) t) = A.seen k s x p t := by
  have ht' : t ∈ cidx ks (DD.legChain (twin c Fs Gs r p)) := by rw [(H.legs p hp he r hr).2.1]; exact ht
  unfold seen
  rcases H.place hW hp he with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, hk, rfl⟩
  · rw [pv_w1 hD ks τ (H.twin_wire hr (List.getElem_mem hj)) ht', copyVal_wire hW _ x hj (.inl rfl) ht]
    exact hx ⟨⟨j, hj⟩, ⟨t, ht⟩⟩
  · rw [pv_w2 hD ks τ (H.twin_wire hr (List.getElem_mem hj)) ht']
    rw [chain_snd hW hj] at ht
    rw [copyVal_wire hW _ x hj (.inr rfl) ht]
    exact hx ⟨⟨j, hj⟩, ⟨t, ht⟩⟩
  · obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.1 (H.slot r hr i hk)
    rw [List.getD_eq_getElem _ _ hi] at e
    rw [copyVal_bnd hW, if_pos hk, ← hs i hk t, ← pv_bnd hD ks τ hi' (by rw [e]; exact ht'), e]

/-! ## Node values -/

/-- The digits of a leg of the doubled diagram at copy `t` of its node. -/
theorem Doubled.leg_vals (H : Doubled A DD a k env Os Fs Gs c cp) {r : ℕ}
    (hr : r ∈ [0, 1]) {V : Port → List ℕ → ℕ} {ν : ℕ → ℕ}
    (hV : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs r p) t) = V p t)
    {p : Port} (hp : p ∈ A.legs) (he : p ∉ env) {t : List ℕ} (ht : t ∈ cidx ks (A.nodeChain p.node)) :
    ((rcidx ks (DD.tail (twin c Fs Gs r p))).map fun u => dlab (twin c Fs Gs r p) (t ++ u)).map ν =
      (rcidx ks (A.tail p)).map fun u => V p (t ++ u) := by
  rw [(H.legs p hp he r hr).1, List.map_map]
  exact List.map_congr_left fun u hu => hV p hp he _
    (mem_cidx_append ks _ _ _ _ ht ((mem_rcidx ks _ _).1 hu))

/-- A copied node of side `r` other than a discard and a conjugate `F`, its phase index `q`. -/
theorem Doubled.val_side (H : Doubled A DD a k env Os Fs Gs c cp) {r : ℕ}
    (hr : r ∈ [0, 1]) {V : Port → List ℕ → ℕ} {ν : ℕ → ℕ}
    (hV : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs r p) t) = V p t)
    {n : DNode} (hn : n ∈ A.nodes) (hG : among Gs n.id = false)
    (hF : r = 1 → among Fs n.id = false) (q : ℕ) {t : List ℕ} (ht : t ∈ cidx ks (A.nodeChain n.id)) :
    val E ν (DD.dnode ks { n with id := c r n.id, ph := q } t) =
      val E id { A.copyNode ks n t V with ph := q } := by
  have ht' : ∀ (o : Bool) (i : ℕ), twin c Fs Gs r ⟨n.id, o, i⟩ = ⟨c r n.id, o, i⟩ := fun o i => by
    unfold twin
    simp only [hG, Bool.false_eq_true, if_false]
    rw [if_neg]
    intro h
    simp only [Bool.and_eq_true] at h
    rw [hF (Nat.eq_of_beq_eq_true h.1.1)] at h
    simp at h
  have key : ∀ o : Bool, ((List.range (if o then n.outs else n.ins).length).flatMap fun i =>
      (rcidx ks (DD.tail ⟨c r n.id, o, i⟩)).map fun u => dlab ⟨c r n.id, o, i⟩ (t ++ u)).map ν =
      (List.range (if o then n.outs else n.ins).length).flatMap fun i =>
        (rcidx ks (A.tail ⟨n.id, o, i⟩)).map fun u => V ⟨n.id, o, i⟩ (t ++ u) := fun o => by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have := H.leg_vals hr hV (side_mem hn o i (List.mem_range.1 hi)) (H.not_env (.inl hG)) ht
    rw [ht'] at this
    exact this
  rw [val_map]
  have h1 := key true
  have h2 := key false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  simp only [dnode, copyNode]
  rw [h1, h2]


theorem portDim_at {A : Diagram} (hid : (A.nodes.map (·.id)).Nodup) {n : DNode} (hn : n ∈ A.nodes)
    (o : Bool) (i : ℕ) : A.portDim ⟨n.id, o, i⟩ = if o then n.outs.getD i 0 else n.ins.getD i 0 := by
  have : A.nodes.find? (fun m => decide (m.id = n.id)) = some n := by
    rw [List.find?_eq_some_iff_getElem]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hn
    refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
    have hne := (List.Nodup.getElem_inj_iff hid (i := j) (j := i)
      (hi := by simpa using lt_trans hj hi) (hj := by simpa using hi)).not.2 (by omega)
    simp only [List.getElem_map] at hne
    simp [hne]
  simp [portDim, this]

theorem Doubled.val_F1 (H : Doubled A DD a k env Os Fs Gs c cp) {V : Port → List ℕ → ℕ} {ν : ℕ → ℕ}
    (hV : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs 1 p) t) = V p t)
    {n : DNode} (hn : n ∈ Fs) {t : List ℕ} (ht : t ∈ cidx ks (A.nodeChain n.id)) :
    val E ν (DD.dnode ks (role c 1 n) t) =
      fou (E.dimv n.dim) (ν (dlab ⟨c 1 n.id, true, 0⟩ t)) (V ⟨n.id, false, 0⟩ t) := by
  obtain ⟨g, e1, e2, e3⟩ := H.kF n hn
  have hA : n ∈ A.nodes := H.nodes.mem_iff.2 (by simp [hn])
  have hp : (⟨n.id, false, 0⟩ : Port) ∈ A.legs := side_mem hA false 0 (by simp [e3])
  have h2 := H.leg_vals (by simp) hV hp (H.not_env (.inr rfl)) ht
  have et : twin c Fs Gs 1 ⟨n.id, false, 0⟩ = ⟨c 1 n.id, false, 0⟩ := by simp [twin, g]
  rw [H.tl n (by simp [hn]), et] at h2
  simp only [rcidx_nil, List.map_cons, List.map_nil, List.append_nil] at h2
  rw [val_map]
  simp only [dnode, role, e1, e2, e3, List.length_singleton, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, (H.inner n hn).1, rcidx_nil, List.map_cons, List.map_nil, h2]
  rfl

theorem Doubled.val_F2 (H : Doubled A DD a k env Os Fs Gs c cp) {ν : ℕ → ℕ}
    {n : DNode} (hn : n ∈ Fs) (t : List ℕ) :
    val E ν (DD.dnode ks (role c 2 n) t) = fou (E.dimv n.dim) (ν (dlab ⟨c 2 n.id, true, 0⟩ t))
      (ν (dlab ⟨c 2 n.id, false, 0⟩ t)) := by
  obtain ⟨g, e1, e2, e3⟩ := H.kF n hn
  obtain ⟨-, i2, i3, -⟩ := H.inner n hn
  rw [val_map]
  simp only [dnode, role, e1, e2, e3, List.length_singleton, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, i2, i3, rcidx_nil, List.map_cons, List.map_nil]
  rfl

theorem Doubled.val_F3 (H : Doubled A DD a k env Os Fs Gs c cp) {V : Port → List ℕ → ℕ} {ν : ℕ → ℕ}
    (hV : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs 1 p) t) = V p t)
    {n : DNode} (hn : n ∈ Fs) {t : List ℕ} (ht : t ∈ cidx ks (A.nodeChain n.id)) :
    val E ν (DD.dnode ks (role c 3 n) t) =
      fou (E.dimv n.dim) (V ⟨n.id, true, 0⟩ t) (ν (dlab ⟨c 3 n.id, false, 0⟩ t)) := by
  obtain ⟨g, e1, e2, e3⟩ := H.kF n hn
  have hA : n ∈ A.nodes := H.nodes.mem_iff.2 (by simp [hn])
  have hp : (⟨n.id, true, 0⟩ : Port) ∈ A.legs := side_mem hA true 0 (by simp [e2])
  have h2 := H.leg_vals (by simp) hV hp (H.not_env (.inl g)) ht
  have et : twin c Fs Gs 1 ⟨n.id, true, 0⟩ = ⟨c 3 n.id, true, 0⟩ := by
    simp [twin, g, mem_among hn]
  have htl := (H.legs _ hp (H.not_env (.inl g)) 1 (by simp)).1
  rw [H.tl n (by simp [hn]), et] at htl
  rw [H.tl n (by simp [hn]), et] at h2
  simp only [htl, rcidx_nil, List.map_cons, List.map_nil, List.append_nil] at h2
  rw [val_map]
  simp only [dnode, role, e1, e2, e3, List.length_singleton, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, (H.inner n hn).2.2.2.1, htl, rcidx_nil, List.map_cons,
    List.map_nil, h2]
  rfl

theorem Doubled.val_G (H : Doubled A DD a k env Os Fs Gs c cp) {V V' : Port → List ℕ → ℕ} {ν : ℕ → ℕ}
    (hV : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs 0 p) t) = V p t)
    (hV' : ∀ p ∈ A.legs, p ∉ env → ∀ t ∈ cidx ks (A.legChain p), ν (dlab (twin c Fs Gs 1 p) t) = V' p t)
    {n : DNode} (hn : n ∈ Gs) {t : List ℕ} (ht : t ∈ cidx ks (A.nodeChain n.id)) :
    val E ν (DD.dnode ks (capN c n) t) =
      tZ (E.dimv n.dim) (E.phase 0) [V ⟨n.id, false, 0⟩ t, V' ⟨n.id, false, 0⟩ t] := by
  obtain ⟨e1, e2, e3, e4⟩ := H.kG n hn
  have hA : n ∈ A.nodes := H.nodes.mem_iff.2 (by simp [hn])
  have hp : (⟨n.id, false, 0⟩ : Port) ∈ A.legs := side_mem hA false 0 (by simp [e3])
  have he := H.not_env (p := ⟨n.id, false, 0⟩) (.inr rfl)
  have g0 := H.leg_vals (by simp) hV hp he ht
  have g1 := H.leg_vals (by simp) hV' hp he ht
  have t0 := (H.legs _ hp he 0 (by simp)).1
  have t1 := (H.legs _ hp he 1 (by simp)).1
  have et : ∀ r, twin c Fs Gs r ⟨n.id, false, 0⟩ = ⟨c 0 n.id, false, r⟩ := fun r => by
    simp [twin, mem_among hn]
  rw [H.tl n (by simp [hn]), et] at g0 g1 t0 t1
  simp only [t0, t1, rcidx_nil, List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at g0 g1
  rw [val_map]
  simp only [dnode, capN, List.length_nil, List.range_zero, List.flatMap_nil, List.length_cons,
    show List.range (0 + 1 + 1) = [0, 1] from rfl, List.flatMap_cons, List.append_nil, t0, t1, rcidx_nil,
    List.map_cons, List.map_nil, g0, g1, List.cons_append, List.nil_append]
  rfl

/-! ## The doubled sum -/

/-- The product over the copies of the nodes `ns` at the slot values `s` and the wire values `x`. -/
noncomputable def nodesProd (A : Diagram) (E : Env) {ks : ℕ → ℕ} (k : ℕ) (ns : List DNode)
    (s : ℕ → List ℕ → ℕ) {b : A.WireCopy ks → ℕ} (x : (w : A.WireCopy ks) → Fin (b w)) : ℂ :=
  ∏ q : A.NodeCopy ks ns, val E id (A.copyNode ks ns[q.1] q.2.1 (A.seen k s x))

/-- The two ends at each copy of each discard are at one value. -/
noncomputable def caps (A : Diagram) (E : Env) {ks : ℕ → ℕ} (k : ℕ) (Gs : List DNode)
    (s s' : ℕ → List ℕ → ℕ) {b b' : A.WireCopy ks → ℕ} (x : (w : A.WireCopy ks) → Fin (b w))
    (x' : (w : A.WireCopy ks) → Fin (b' w)) : ℂ :=
  ∏ q : A.NodeCopy ks Gs, tZ (E.dimv Gs[q.1].dim) (E.phase 0)
    [A.seen k s x ⟨Gs[q.1].id, false, 0⟩ q.2.1, A.seen k s' x' ⟨Gs[q.1].id, false, 0⟩ q.2.1]

theorem sum_pi_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (b : ι → ℕ)
    (b' : κ → ℕ) (f : ((i : ι) → Fin (b i)) → ((i : κ) → Fin (b' i)) → ℂ) :
    ∑ X : (i : ι ⊕ κ) → Fin (Sum.elim b b' i), f (fun i => X (.inl i)) (fun i => X (.inr i)) =
      ∑ x, ∑ y, f x y := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi fun i => Fin (Sum.elim b b' i)) _ _ fun _ => rfl

theorem slot_cover {a k i : ℕ} (hak : a ≤ k) (hi : i < 2 * k) :
    ∃ r ∈ [0, 1], ∃ j < k, slotOf a k r j = i := by
  unfold slotOf
  by_cases h1 : i < a
  · exact ⟨0, by simp, i, by omega, by simp [h1]⟩
  by_cases h2 : i < 2 * a
  · exact ⟨1, by simp, i - a, by omega, by rw [if_pos (by omega)]; omega⟩
  by_cases h3 : i < a + k
  · exact ⟨0, by simp, i - a, by omega, by rw [if_neg (by omega)]; omega⟩
  · exact ⟨1, by simp, i - k, by omega, by rw [if_neg (by omega)]; omega⟩

theorem Doubled.bnd_env (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) {i : ℕ} (hk : i < k)
    (hi : i < A.bnd.length) : A.bnd[i] ∉ env := by
  rw [← H.bnd]
  intro h
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_drop] at e
  have := (List.Nodup.getElem_inj_iff (ends_nodup hW).2).1 e
  omega

theorem Doubled.beside_lt (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) {E : Env} {ks : ℕ → ℕ}
    {s s' : ℕ → List ℕ → ℕ}
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (hs' : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s' i t < E.dimv (A.portDim A.bnd[i])) :
    ∀ i (hi : i < DD.bnd.length), ∀ t ∈ cidx ks (DD.legChain DD.bnd[i]),
      beside a k s s' i t < E.dimv (DD.portDim DD.bnd[i]) := by
  intro i hi t ht
  obtain ⟨r, hr, j, hj, rfl⟩ := slot_cover H.ak (H.blen ▸ hi)
  have hjA : j < A.bnd.length := lt_of_lt_of_le hj H.klen
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 (H.slot r hr j hj)
  rw [List.getD_eq_getElem _ _ hjA] at e
  obtain ⟨-, l2, l3⟩ := H.legs _ (bnd_legs hW (List.getElem_mem hjA)) (H.bnd_env hW hj hjA) r hr
  rw [e] at ht ⊢
  rw [l2] at ht
  rw [l3]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [(beside_slot H.ak s s' hj).1]; exact hs j hjA hj t ht
  · rw [(beside_slot H.ak s s' hj).2]; exact hs' j hjA hj t ht

set_option maxHeartbeats 1000000 in
/-- The doubled diagram as a sum over the wires of `A`, once for each side. -/
theorem Doubled.sum (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (hD : WF DD) (E : Env)
    (ks : ℕ → ℕ) (s s' : ℕ → List ℕ → ℕ)
    (hc : ∀ n ∈ Os, ∀ os is, val E id ⟨n.kind, os, is, n.dim, cp n⟩ =
      (starRingEnd ℂ) (val E id ⟨n.kind, os, is, n.dim, n.ph⟩))
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (hs' : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s' i t < E.dimv (A.portDim A.bnd[i])) :
    DD.evalD E ks (beside a k s s') =
      ∑ x : (w : A.WireCopy ks) → Fin (E.dimv (A.wireDim w.1)),
      ∑ x' : (w : A.WireCopy ks) → Fin (E.dimv (A.wireDim w.1)),
        A.nodesProd E k Os s x * A.nodesProd E k Fs s x *
          (starRingEnd ℂ) (A.nodesProd E k Os s' x' * A.nodesProd E k Fs s' x') * A.caps E k Gs s s' x x' := by
  have hwd : ∀ j (hj : j < A.wires.length), A.wireDim j = A.portDim A.wires[j].1 := fun j hj => by
    simp [wireDim, List.getElem?_eq_getElem hj]
  have hFA : ∀ n ∈ Fs, n ∈ A.nodes := fun n hn => H.nodes.mem_iff.2 (by simp [hn])
  have hOA : ∀ n ∈ Os, n ∈ A.nodes := fun n hn => H.nodes.mem_iff.2 (by simp [hn])
  have hGA : ∀ n ∈ Gs, n ∈ A.nodes := fun n hn => H.nodes.mem_iff.2 (by simp [hn])
  have hSD := H.beside_lt hW hs hs'
  let bw : A.WireCopy ks → ℕ := fun w => E.dimv (A.wireDim w.1)
  let bf : A.NodeCopy ks Fs → ℕ := fun q => E.dimv Fs[q.1].dim
  let lab : A.WireCopy ks ⊕ (A.WireCopy ks ⊕ (A.NodeCopy ks Fs ⊕ A.NodeCopy ks Fs)) → ℕ :=
    Sum.elim (fun w => dlab (twin c Fs Gs 0 A.wires[w.1].1) w.2.1)
      (Sum.elim (fun w => dlab (twin c Fs Gs 1 A.wires[w.1].1) w.2.1)
        (Sum.elim (fun q => dlab ⟨c 1 Fs[q.1].id, true, 0⟩ q.2.1)
          fun q => dlab ⟨c 2 Fs[q.1].id, true, 0⟩ q.2.1))
  -- the first ends of the wires, side by side
  have hfst : ((A.wires.map fun w => twin c Fs Gs 0 w.1) ++ ((A.wires.map fun w => twin c Fs Gs 1 w.1) ++
      ((Fs.map fun n => (⟨c 1 n.id, true, 0⟩ : Port)) ++ Fs.map fun n => (⟨c 2 n.id, true, 0⟩ : Port)))).Nodup := by
    have h1 : (DD.wires.map (·.1)).Nodup := (List.nodup_append.1 (ends_nodup hD).1).1
    have := (H.dwires.map (·.1)).nodup_iff.1 h1
    simpa [List.map_append, List.map_map, Function.comp_def] using this
  obtain ⟨n1, nr, d1⟩ := List.nodup_append.1 hfst
  obtain ⟨n2, nr', d2⟩ := List.nodup_append.1 nr
  obtain ⟨n3, n4, d3⟩ := List.nodup_append.1 nr'
  have mW : ∀ (r : ℕ) (w : A.WireCopy ks), twin c Fs Gs r A.wires[w.1].1 ∈
      A.wires.map fun w => twin c Fs Gs r w.1 := fun r w => List.mem_map.2 ⟨_, List.getElem_mem w.1.2, rfl⟩
  have mF : ∀ (r : ℕ) (q : A.NodeCopy ks Fs), (⟨c r Fs[q.1].id, true, 0⟩ : Port) ∈
      Fs.map fun n => ⟨c r n.id, true, 0⟩ := fun r q => List.mem_map.2 ⟨_, List.getElem_mem q.1.2, rfl⟩
  have injW : ∀ r, (A.wires.map fun w => twin c Fs Gs r w.1).Nodup → ∀ w w' : A.WireCopy ks,
      dlab (twin c Fs Gs r A.wires[w.1].1) w.2.1 = dlab (twin c Fs Gs r A.wires[w'.1].1) w'.2.1 → w = w' := by
    rintro r hr ⟨j, t, ht⟩ ⟨j', t', ht'⟩ h
    obtain ⟨hp, rfl⟩ := dlab_inj h
    have : j = j' := Fin.ext ((List.Nodup.getElem_inj_iff hr (i := j) (j := j') (hi := by simp)
      (hj := by simp)).1 (by simpa using hp))
    subst this
    rfl
  have injF : ∀ r, (Fs.map fun n => (⟨c r n.id, true, 0⟩ : Port)).Nodup → ∀ q q' : A.NodeCopy ks Fs,
      dlab ⟨c r Fs[q.1].id, true, 0⟩ q.2.1 = dlab ⟨c r Fs[q'.1].id, true, 0⟩ q'.2.1 → q = q' := by
    rintro r hr ⟨j, t, ht⟩ ⟨j', t', ht'⟩ h
    obtain ⟨hp, rfl⟩ := dlab_inj h
    have : j = j' := Fin.ext ((List.Nodup.getElem_inj_iff hr (i := j) (j := j') (hi := by simp)
      (hj := by simp)).1 (by simpa using hp))
    subst this
    rfl
  have hinj : Function.Injective lab := by
    rintro (w | w | w | w) (w' | w' | w' | w') h <;> simp only [lab, Sum.elim_inl, Sum.elim_inr] at h
    · rw [injW 0 n1 _ _ h]
    · exact absurd (dlab_inj h).1 (d1 _ (mW 0 w) _ (List.mem_append_left _ (mW 1 w')))
    · exact absurd (dlab_inj h).1 (d1 _ (mW 0 w) _ (List.mem_append_right _ (List.mem_append_left _ (mF 1 w'))))
    · exact absurd (dlab_inj h).1 (d1 _ (mW 0 w) _ (List.mem_append_right _ (List.mem_append_right _ (mF 2 w'))))
    · exact absurd (dlab_inj h).1.symm (d1 _ (mW 0 w') _ (List.mem_append_left _ (mW 1 w)))
    · rw [injW 1 n2 _ _ h]
    · exact absurd (dlab_inj h).1 (d2 _ (mW 1 w) _ (List.mem_append_left _ (mF 1 w')))
    · exact absurd (dlab_inj h).1 (d2 _ (mW 1 w) _ (List.mem_append_right _ (mF 2 w')))
    · exact absurd (dlab_inj h).1.symm (d1 _ (mW 0 w') _ (List.mem_append_right _ (List.mem_append_left _ (mF 1 w))))
    · exact absurd (dlab_inj h).1.symm (d2 _ (mW 1 w') _ (List.mem_append_left _ (mF 1 w)))
    · rw [injF 1 n3 _ _ h]
    · exact absurd (dlab_inj h).1 (d3 _ (mF 1 w) _ (mF 2 w'))
    · exact absurd (dlab_inj h).1.symm (d1 _ (mW 0 w') _ (List.mem_append_right _ (List.mem_append_right _ (mF 2 w))))
    · exact absurd (dlab_inj h).1.symm (d2 _ (mW 1 w') _ (List.mem_append_right _ (mF 2 w)))
    · exact absurd (dlab_inj h).1.symm (d3 _ (mF 1 w') _ (mF 2 w))
    · rw [injF 2 n4 _ _ h]
  have cW : ∀ r ∈ [0, 1], ∀ w ∈ A.wires, DD.legChain (twin c Fs Gs r w.1) = A.legChain w.1 :=
    fun r hr w hw => (H.legs _ (wire_not_bnd hW hw).2.2.1 (H.wire_env hW hw).1 r hr).2.1
  have cF : ∀ n ∈ Fs, DD.legChain ⟨c 1 n.id, true, 0⟩ = A.nodeChain n.id ∧
      DD.legChain ⟨c 2 n.id, true, 0⟩ = A.nodeChain n.id := fun n hn => by
    obtain ⟨i1, -, i3, -⟩ := H.inner n hn
    unfold legChain
    rw [i1, i3]
    simp only [List.append_nil]
    exact ⟨H.ch1 n (by simp [hn]), (H.ch2 n hn).1⟩
  have hmem : ∀ l, l ∈ DD.wdl ks ↔ ∃ i, lab i = l := by
    intro l
    rw [mem_wdl]
    constructor
    · rintro ⟨w, hw, t, ht, rfl⟩
      rcases List.mem_append.1 (H.dwires.mem_iff.1 hw) with h | h
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
        rw [cW 0 (by simp) v hv] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
        exact ⟨.inl ⟨⟨j, hj⟩, ⟨t, ht⟩⟩, rfl⟩
      rcases List.mem_append.1 h with h | h
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
        rw [cW 1 (by simp) v hv] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
        exact ⟨.inr (.inl ⟨⟨j, hj⟩, ⟨t, ht⟩⟩), rfl⟩
      rcases List.mem_append.1 h with h | h
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
        rw [(cF n hn).1] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hn
        exact ⟨.inr (.inr (.inl ⟨⟨j, hj⟩, ⟨t, ht⟩⟩)), rfl⟩
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
        rw [(cF n hn).2] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hn
        exact ⟨.inr (.inr (.inr ⟨⟨j, hj⟩, ⟨t, ht⟩⟩)), rfl⟩
    · rintro ⟨w | w | q | q, rfl⟩
      · have hw : A.wires[w.1] ∈ A.wires := List.getElem_mem w.1.2
        exact ⟨_, H.twin_wire (r := 0) (by simp) hw, w.2.1, by rw [cW 0 (by simp) _ hw]; exact w.2.2, rfl⟩
      · have hw : A.wires[w.1] ∈ A.wires := List.getElem_mem w.1.2
        exact ⟨_, H.twin_wire (r := 1) (by simp) hw, w.2.1, by rw [cW 1 (by simp) _ hw]; exact w.2.2, rfl⟩
      · have hn : Fs[q.1] ∈ Fs := List.getElem_mem q.1.2
        refine ⟨(⟨c 1 Fs[q.1].id, true, 0⟩, ⟨c 2 Fs[q.1].id, false, 0⟩), H.dwires.mem_iff.2 ?_, q.2.1, ?_, rfl⟩
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.2 ⟨_, hn, rfl⟩)))
        · rw [(cF _ hn).1]; exact q.2.2
      · have hn : Fs[q.1] ∈ Fs := List.getElem_mem q.1.2
        refine ⟨(⟨c 2 Fs[q.1].id, true, 0⟩, ⟨c 3 Fs[q.1].id, false, 0⟩), H.dwires.mem_iff.2 ?_, q.2.1, ?_, rfl⟩
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.2 ⟨_, hn, rfl⟩)))
        · rw [(cF _ hn).2]; exact q.2.2
  have hnd := (dlabs_perm hD ks).nodup_iff.1 (dlabs_nodup DD ks (legs_nodup_of DD hD.ids))
  -- the summand
  let T : ((w : A.WireCopy ks) → Fin (bw w)) → ((w : A.WireCopy ks) → Fin (bw w)) →
      ((q : A.NodeCopy ks Fs) → Fin (bf q)) → ((q : A.NodeCopy ks Fs) → Fin (bf q)) → ℂ :=
    fun x x' y y' => A.nodesProd E k Os s x * ((starRingEnd ℂ) (A.nodesProd E k Os s' x') * (A.nodesProd E k Fs s x *
      ((∏ q : A.NodeCopy ks Fs, fou (bf q) (y q) (A.seen k s' x' ⟨Fs[q.1].id, false, 0⟩ q.2.1)) *
      ((∏ q : A.NodeCopy ks Fs, fou (bf q) (y' q) (y q)) *
      ((∏ q : A.NodeCopy ks Fs, fou (bf q) (A.seen k s' x' ⟨Fs[q.1].id, true, 0⟩ q.2.1) (y' q)) *
        A.caps E k Gs s s' x x')))))
  have h1 : DD.evalD E ks (beside a k s s') = ∑ X : (i : A.WireCopy ks ⊕ (A.WireCopy ks ⊕
      (A.NodeCopy ks Fs ⊕ A.NodeCopy ks Fs))) → Fin (Sum.elim bw (Sum.elim bw (Sum.elim bf bf)) i),
      T (fun w => X (.inl w)) (fun w => X (.inr (.inl w))) (fun q => X (.inr (.inr (.inl q))))
        fun q => X (.inr (.inr (.inr q))) := by
    rw [evalD_pin hD E ks _ hSD]
    refine sumOver_index _ _ _ (List.nodup_append.1 hnd).1 lab hinj hmem _ ?_ _ _ ?_
    · rintro (w | w | q | q)
      · have hw : A.wires[w.1] ∈ A.wires := List.getElem_mem w.1.2
        simp only [lab, Sum.elim_inl, dport_dlab, bw]
        rw [(H.legs _ (wire_not_bnd hW hw).2.2.1 (H.wire_env hW hw).1 0 (by simp)).2.2, hwd] <;> rfl
      · have hw : A.wires[w.1] ∈ A.wires := List.getElem_mem w.1.2
        simp only [lab, Sum.elim_inl, Sum.elim_inr, dport_dlab, bw]
        rw [(H.legs _ (wire_not_bnd hW hw).2.2.1 (H.wire_env hW hw).1 1 (by simp)).2.2, hwd] <;> rfl
      · simp only [lab, Sum.elim_inl, Sum.elim_inr, dport_dlab, bf]
        exact congrArg E.dimv (H.inner _ (List.getElem_mem q.1.2 : Fs[q.1] ∈ Fs)).2.2.2.2.1
      · simp only [lab, Sum.elim_inr, dport_dlab, bf]
        exact congrArg E.dimv (H.inner _ (List.getElem_mem q.1.2 : Fs[q.1] ∈ Fs)).2.2.2.2.2
    · intro X τ hX hr
      have hsl : ∀ i t, τ (slab i t) = beside a k s s' i t := fun i t => by
        rw [hr _ fun h => ?_, slotsD_slab]
        obtain ⟨w, -, u, -, e⟩ := (DD.mem_wdl ks _).1 h
        exact dlab_ne_slab _ u i t e.symm
      have V0 := fun p hp he t ht => H.pv_twin hW hD (r := 0) (by simp) s (fun w => X (.inl w)) τ
        (fun w => hX (.inl w)) (fun i hi t => by rw [hsl, (beside_slot H.ak s s' hi).1]) (p := p) hp he (t := t) ht
      have V1 := fun p hp he t ht => H.pv_twin hW hD (r := 1) (by simp) s' (fun w => X (.inr (.inl w))) τ
        (fun w => hX (.inr (.inl w))) (fun i hi t => by rw [hsl, (beside_slot H.ak s s' hi).2]) (p := p) hp he (t := t) ht
      show DD.prodD E ks (DD.pv ks τ) = _
      unfold prodD
      rw [(H.dnodes.map _).prod_eq]
      simp only [List.map_append, List.prod_append]
      have w12 : ∀ n ∈ Fs, ((⟨c 1 n.id, true, 0⟩, ⟨c 2 n.id, false, 0⟩) : Port × Port) ∈ DD.wires := fun n hn =>
        H.dwires.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.2 ⟨n, hn, rfl⟩))))
      have w23 : ∀ n ∈ Fs, ((⟨c 2 n.id, true, 0⟩, ⟨c 3 n.id, false, 0⟩) : Port × Port) ∈ DD.wires := fun n hn =>
        H.dwires.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.2 ⟨n, hn, rfl⟩))))
      have c12 : ∀ n ∈ Fs, DD.legChain ⟨c 2 n.id, false, 0⟩ = A.nodeChain n.id := fun n hn => by
        rw [← (cF n hn).1]; exact (legChain_wire hD (w12 n hn)).symm
      have c23 : ∀ n ∈ Fs, DD.legChain ⟨c 3 n.id, false, 0⟩ = A.nodeChain n.id := fun n hn => by
        rw [← (cF n hn).2]; exact (legChain_wire hD (w23 n hn)).symm
      refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)))))
      · exact prod_nodes_as A DD ks Os _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t))
          (fun n t => val E id (A.copyNode ks n t (A.seen k s fun w => X (.inl w)))) fun n hn =>
          ⟨H.ch0 n (hOA n hn), fun t ht => H.val_side (by simp) V0 (hOA n hn) (H.kO n hn).2
            (by simp) n.ph ht⟩
      · refine (prod_nodes_as A DD ks Os _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t))
          (fun n t => (starRingEnd ℂ) (val E id (A.copyNode ks n t (A.seen k s' fun w => X (.inr (.inl w))))))
          fun n hn => ⟨H.ch1 n (by simp [hn]), fun t ht => ?_⟩).trans (map_prod _ _ _).symm
        refine Eq.trans ?_ (hc n hn _ _)
        exact H.val_side (by simp) V1 (hOA n hn) (H.kO n hn).2 (fun _ => (H.kO n hn).1) (cp n) ht
      · exact prod_nodes_as A DD ks Fs _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t))
          (fun n t => val E id (A.copyNode ks n t (A.seen k s fun w => X (.inl w)))) fun n hn =>
          ⟨H.ch0 n (hFA n hn), fun t ht => H.val_side (by simp) V0 (hFA n hn) (H.kF n hn).1
            (by simp) n.ph ht⟩
      · refine (prod_nodes_as A DD ks Fs _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t)) (fun n t =>
          fou (E.dimv n.dim) (τ (dlab ⟨c 1 n.id, true, 0⟩ t)) (A.seen k s' (fun w => X (.inr (.inl w)))
            ⟨n.id, false, 0⟩ t)) fun n hn => ⟨H.ch1 n (by simp [hn]), fun t ht => ?_⟩).trans
          (Finset.prod_congr rfl fun q _ => ?_)
        · rw [H.val_F1 V1 hn ht, pv_w1 hD ks τ (w12 n hn) (by rw [(cF n hn).1]; exact ht)]
        · have := hX (.inr (.inr (.inl q)))
          simp only [lab, Sum.elim_inl, Sum.elim_inr] at this
          rw [this]; rfl
      · refine (prod_nodes_as A DD ks Fs _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t)) (fun n t =>
          fou (E.dimv n.dim) (τ (dlab ⟨c 2 n.id, true, 0⟩ t)) (τ (dlab ⟨c 1 n.id, true, 0⟩ t)))
          fun n hn => ⟨(H.ch2 n hn).1, fun t ht => ?_⟩).trans (Finset.prod_congr rfl fun q _ => ?_)
        · rw [H.val_F2 hn, pv_w1 hD ks τ (w23 n hn) (by rw [(cF n hn).2]; exact ht),
            pv_w2 hD ks τ (w12 n hn) (by rw [c12 n hn]; exact ht)]
        · have h3 := hX (.inr (.inr (.inl q)))
          have h4 := hX (.inr (.inr (.inr q)))
          simp only [lab, Sum.elim_inl, Sum.elim_inr] at h3 h4
          rw [h3, h4]
      · refine (prod_nodes_as A DD ks Fs _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t)) (fun n t =>
          fou (E.dimv n.dim) (A.seen k s' (fun w => X (.inr (.inl w))) ⟨n.id, true, 0⟩ t)
            (τ (dlab ⟨c 2 n.id, true, 0⟩ t))) fun n hn => ⟨(H.ch2 n hn).2, fun t ht => ?_⟩).trans
          (Finset.prod_congr rfl fun q _ => ?_)
        · rw [H.val_F3 V1 hn ht, pv_w2 hD ks τ (w23 n hn) (by rw [c23 n hn]; exact ht)]
        · have := hX (.inr (.inr (.inr q)))
          simp only [lab, Sum.elim_inr] at this
          rw [this]; rfl
      · exact prod_nodes_as A DD ks Gs _ (fun n t => val E (DD.pv ks τ) (DD.dnode ks n t)) (fun n t =>
          tZ (E.dimv n.dim) (E.phase 0) [A.seen k s (fun w => X (.inl w)) ⟨n.id, false, 0⟩ t,
            A.seen k s' (fun w => X (.inr (.inl w))) ⟨n.id, false, 0⟩ t]) fun n hn =>
          ⟨H.ch0 n (hGA n hn), fun t ht => H.val_G V0 V1 hn ht⟩
  rw [h1]
  rw [sum_pi_sum bw (Sum.elim bw (Sum.elim bf bf)) fun x z =>
    T x (fun w => z (.inl w)) (fun q => z (.inr (.inl q))) fun q => z (.inr (.inr q))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_pi_sum bw (Sum.elim bf bf) fun x' z => T x x' (fun q => z (.inl q)) fun q => z (.inr q)]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [sum_pi_sum bf bf fun y y' => T x x' y y']
  have hF : ∑ y : (q : A.NodeCopy ks Fs) → Fin (bf q), ∑ y' : (q : A.NodeCopy ks Fs) → Fin (bf q),
      (∏ q, fou (bf q) (y q) (A.seen k s' x' ⟨Fs[q.1].id, false, 0⟩ q.2.1)) *
      ((∏ q, fou (bf q) (y' q) (y q)) * ∏ q, fou (bf q) (A.seen k s' x' ⟨Fs[q.1].id, true, 0⟩ q.2.1) (y' q)) =
      (starRingEnd ℂ) (A.nodesProd E k Fs s' x') := by
    unfold nodesProd
    rw [map_prod]
    have e1 : ∀ q : A.NodeCopy ks Fs, (starRingEnd ℂ) (val E id (A.copyNode ks Fs[q.1] q.2.1 (A.seen k s' x'))) =
        ∑ v : Fin (bf q), ∑ v' : Fin (bf q), fou (bf q) v (A.seen k s' x' ⟨Fs[q.1].id, false, 0⟩ q.2.1) *
          fou (bf q) v' v * fou (bf q) (A.seen k s' x' ⟨Fs[q.1].id, true, 0⟩ q.2.1) v' := by
      intro q
      have hn : Fs[q.1] ∈ Fs := List.getElem_mem q.1.2
      obtain ⟨g, k1, k2, k3⟩ := H.kF _ hn
      have hA := hFA _ hn
      have po := side_mem hA true 0 (by show 0 < Fs[q.1].outs.length; rw [k2]; exact Nat.one_pos)
      have pi := side_mem hA false 0 (by show 0 < Fs[q.1].ins.length; rw [k3]; exact Nat.one_pos)
      have t1 := H.tl _ (by simp [hn] : Fs[q.1] ∈ Fs ++ Gs) true
      have t0 := H.tl _ (by simp [hn] : Fs[q.1] ∈ Fs ++ Gs) false
      have do_ : A.portDim ⟨Fs[q.1].id, true, 0⟩ = Fs[q.1].dim := by
        rw [portDim_at hW.ids hA]; show Fs[q.1].outs.getD 0 0 = _; rw [k2]; rfl
      have di : A.portDim ⟨Fs[q.1].id, false, 0⟩ = Fs[q.1].dim := by
        rw [portDim_at hW.ids hA]; show Fs[q.1].ins.getD 0 0 = _; rw [k3]; rfl
      have lo := H.seen_lt (E := E) hW s' hs' x' po (H.not_env (.inl g)) (t := q.2.1)
        (by unfold legChain; rw [t1, List.append_nil]; exact q.2.2)
      have li := H.seen_lt (E := E) hW s' hs' x' pi (H.not_env (.inl g)) (t := q.2.1)
        (by unfold legChain; rw [t0, List.append_nil]; exact q.2.2)
      rw [do_] at lo
      rw [di] at li
      rw [fou_three _ _ _ lo li]
      congr 1
      simp only [copyNode, k1, k2, k3, List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, t1, t0, rcidx_nil, List.map_cons, List.map_nil]
      rfl
    rw [Finset.prod_congr rfl fun q _ => e1 q, ← prod_sum_pi fun q v => ∑ v' : Fin (bf q),
      fou (bf q) v (A.seen k s' x' ⟨Fs[q.1].id, false, 0⟩ q.2.1) * fou (bf q) v' v *
        fou (bf q) (A.seen k s' x' ⟨Fs[q.1].id, true, 0⟩ q.2.1) v']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← prod_sum_pi fun q v' => fou (bf q) (y q) (A.seen k s' x' ⟨Fs[q.1].id, false, 0⟩ q.2.1) *
      fou (bf q) v' (y q) * fou (bf q) (A.seen k s' x' ⟨Fs[q.1].id, true, 0⟩ q.2.1) v']
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
  rw [map_mul, ← hF]
  simp only [T, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring


/-! ## The trace -/

theorem prod_nodes_at (A : Diagram) (ks : ℕ → ℕ) (ns : List DNode) (f g : DNode → List ℕ → ℂ)
    (h : ∀ n ∈ ns, ∀ t ∈ cidx ks (A.nodeChain n.id), f n t = g n t) :
    (ns.map fun n => ((cidx ks (A.nodeChain n.id)).map (f n)).prod).prod =
      ∏ q : A.NodeCopy ks ns, g ns[q.1] q.2.1 := by
  have := prod_nodes_as A A ks ns id f g fun n hn => ⟨rfl, h n hn⟩
  rwa [List.map_id] at this

theorem join_at (k : ℕ) (s : ℕ → List ℕ → ℕ) {b : A.EnvCopy ks env → ℕ}
    (e : (q : A.EnvCopy ks env) → Fin (b q)) {j : ℕ} (hj : j < env.length) {t : List ℕ}
    (ht : t ∈ cidx ks (A.legChain env[j])) : A.join ks env k s e (k + j) t = e ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := by
  have gen : ∀ m, m = j → (if h : ∃ hj : m < env.length, t ∈ cidx ks (A.legChain env[m]) then
      (e ⟨⟨m, h.1⟩, ⟨t, h.2⟩⟩ : ℕ) else 0) = e ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ := by
    rintro _ rfl
    exact dif_pos ⟨hj, ht⟩
  unfold join
  rw [if_neg (by omega)]
  exact gen _ (by omega)

theorem Doubled.bnd_ge (H : Doubled A DD a k env Os Fs Gs c cp) {i : ℕ} (hk : k ≤ i)
    (hi : i < A.bnd.length) : ∃ hj : i - k < env.length, env[i - k] = A.bnd[i] := by
  have h := H.bnd
  subst h
  refine ⟨by simp; omega, ?_⟩
  simp only [List.getElem_drop]
  congr 1
  omega

theorem Doubled.join_lt (H : Doubled A DD a k env Os Fs Gs c cp) (s : ℕ → List ℕ → ℕ)
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx ks (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (e : (q : A.EnvCopy ks env) → Fin (E.dimv (A.portDim env[q.1]))) (i : ℕ) (hi : i < A.bnd.length)
    (t : List ℕ) (ht : t ∈ cidx ks (A.legChain A.bnd[i])) :
    A.join ks env k s e i t < E.dimv (A.portDim A.bnd[i]) := by
  by_cases hk : i < k
  · unfold join
    rw [if_pos hk]
    exact hs i hi hk t ht
  · obtain ⟨hj, h⟩ := H.bnd_ge (by omega) hi
    rw [← h] at ht ⊢
    have := join_at k s e hj ht
    rw [show k + (i - k) = i by omega] at this
    rw [this]
    exact (e _).2

/-- The entry of `A` with its open ends at the values `e`, as a sum over the wires. -/
theorem Doubled.entry_sum (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (E : Env)
    (s : ℕ → List ℕ → ℕ)
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1]))) :
    A.openEntry E E.mult (A.join E.mult env k s e) =
      ∑ x : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
        A.nodesProd E k Os s x * A.nodesProd E k Fs s x *
          ∏ q : A.NodeCopy E.mult Gs, tZ (E.dimv Gs[q.1].dim) (E.phase 0)
            [A.join E.mult env k s e (k + q.1) q.2.1, A.seen k s x ⟨Gs[q.1].id, false, 0⟩ q.2.1] := by
  have hj := H.join_lt s hs e
  have hsame : ∀ i < k, ∀ t, A.join E.mult env k s e i t = s i t := fun i hi t => by
    unfold join; rw [if_pos hi]
  rw [entry_evalD hW _ hj, evalD_sum hW E E.mult _ hj]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hback : (∏ n : Fin A.nodes.length, ∏ t : Copies E.mult (A.nodeChain A.nodes[n].id),
      val E id (A.copyNode E.mult A.nodes[n] t.1 (A.copyVal (A.join E.mult env k s e) (A.wireVals x)))) =
      (A.nodes.map fun n => ((cidx E.mult (A.nodeChain n.id)).map fun t =>
        val E id (A.copyNode E.mult n t (A.copyVal (A.join E.mult env k s e) (A.wireVals x)))).prod).prod := by
    rw [prod_map_fin]
    exact Finset.prod_congr rfl fun n _ => (prod_map_copies E.mult (A.nodeChain A.nodes[n].id) fun t =>
      val E id (A.copyNode E.mult A.nodes[n] t (A.copyVal (A.join E.mult env k s e) (A.wireVals x)))).symm
  rw [hback, (H.nodes.map _).prod_eq]
  simp only [List.map_append, List.prod_append]
  have pure_ : ∀ n ∈ A.nodes, among Gs n.id = false → ∀ t ∈ cidx E.mult (A.nodeChain n.id),
      val E id (A.copyNode E.mult n t (A.copyVal (A.join E.mult env k s e) (A.wireVals x))) =
        val E id (A.copyNode E.mult n t (A.seen k s x)) := by
    intro n hn hg t ht
    have key : ∀ o : Bool, ((List.range (if o then n.outs else n.ins).length).flatMap fun i =>
        (rcidx E.mult (A.tail ⟨n.id, o, i⟩)).map fun u =>
          A.copyVal (A.join E.mult env k s e) (A.wireVals x) ⟨n.id, o, i⟩ (t ++ u)) =
        (List.range (if o then n.outs else n.ins).length).flatMap fun i =>
          (rcidx E.mult (A.tail ⟨n.id, o, i⟩)).map fun u => A.seen k s x ⟨n.id, o, i⟩ (t ++ u) := fun o =>
      List.flatMap_congr fun i hi => List.map_congr_left fun u hu =>
        H.seen_eq hW s _ hsame x (side_mem hn o i (List.mem_range.1 hi)) (H.not_env (.inl hg))
          (mem_cidx_append E.mult _ _ _ _ ht ((mem_rcidx E.mult _ _).1 hu))
    have h1 := key true
    have h2 := key false
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    simp only [copyNode]
    rw [h1, h2]
  rw [mul_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · exact prod_nodes_at A E.mult Os _ (fun n t => val E id (A.copyNode E.mult n t (A.seen k s x)))
      fun n hn t ht => pure_ n (H.nodes.mem_iff.2 (by simp [hn])) (H.kO n hn).2 t ht
  · exact prod_nodes_at A E.mult Fs _ (fun n t => val E id (A.copyNode E.mult n t (A.seen k s x)))
      fun n hn t ht => pure_ n (H.nodes.mem_iff.2 (by simp [hn])) (H.kF n hn).1 t ht
  · refine (prod_nodes_at A E.mult Gs _ (fun n t => tZ (E.dimv n.dim) (E.phase 0)
      [A.copyVal (A.join E.mult env k s e) (A.wireVals x) ⟨n.id, true, 0⟩ t,
        A.seen k s x ⟨n.id, false, 0⟩ t]) fun n hn t ht => ?_).trans (Finset.prod_congr rfl fun q _ => ?_)
    · obtain ⟨k1, k2, k3, k4⟩ := H.kG n hn
      have hA : n ∈ A.nodes := H.nodes.mem_iff.2 (by simp [hn])
      have t0 := H.tl n (by simp [hn]) false
      have t1 := H.tl n (by simp [hn]) true
      have pi := side_mem hA false 0 (by simp [k3])
      rw [← H.seen_eq hW s _ hsame x pi (H.not_env (.inr rfl)) (t := t)
        (by unfold legChain; rw [t0, List.append_nil]; exact ht)]
      simp only [copyNode, k1, k2, k3, k4, List.length_singleton, List.range_one, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, t0, t1, rcidx_nil, List.map_cons, List.map_nil]
      rfl
    · have hlen : env.length = Gs.length := by rw [H.envs, List.length_map]
      have hb : k + env.length = A.bnd.length := by
        have := congrArg List.length H.bnd
        rw [List.length_drop] at this
        have := H.klen
        omega
      have hi : k + q.1.1 < A.bnd.length := by have := q.1.2; omega
      obtain ⟨hj', h⟩ := H.bnd_ge (i := k + q.1.1) (by omega) hi
      have hp : (⟨Gs[q.1].id, true, 0⟩ : Port) = A.bnd[k + q.1.1] := by
        rw [← h]
        simp only [H.envs, List.getElem_map, Nat.add_sub_cancel_left]
        rfl
      rw [hp, copyVal_bnd hW]

/-- The trace as a sum over the wires of `A`, once for each side. -/
theorem Doubled.traced_sum (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (E : Env)
    (s s' : ℕ → List ℕ → ℕ) (h0 : ∀ j, ex (E.phase 0 j) = 1)
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (hs' : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      s' i t < E.dimv (A.portDim A.bnd[i])) :
    A.traced E E.mult env k s s' =
      ∑ x : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
      ∑ x' : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
        A.nodesProd E k Os s x * A.nodesProd E k Fs s x *
          (starRingEnd ℂ) (A.nodesProd E k Os s' x' * A.nodesProd E k Fs s' x') * A.caps E k Gs s s' x x' := by
  have hlen : env.length = Gs.length := by rw [H.envs, List.length_map]
  have hget : ∀ (j : ℕ) (h : j < Gs.length), env[j]'(hlen ▸ h) = ⟨Gs[j].id, true, 0⟩ := fun j h => by
    simp only [H.envs, List.getElem_map]
  have hch : ∀ (j : ℕ) (h : j < Gs.length), A.legChain (env[j]'(hlen ▸ h)) = A.nodeChain Gs[j].id :=
    fun j h => by
      rw [hget j h]
      unfold legChain
      rw [H.tl _ (by simp) true, List.append_nil]
  -- each copy of an open end is a copy of its discard
  let φ₀ : A.NodeCopy E.mult Gs → A.EnvCopy E.mult env := fun q =>
    ⟨⟨q.1.1, (by have := q.1.2; omega)⟩, ⟨q.2.1, by
      show q.2.1 ∈ cidx E.mult (A.legChain (env[q.1.1]'(by have := q.1.2; omega)))
      rw [hch _ q.1.2]; exact q.2.2⟩⟩
  have hφ : Function.Bijective φ₀ := by
    constructor
    · rintro ⟨⟨j, hj⟩, t, ht⟩ ⟨⟨j', hj'⟩, t', ht'⟩ h
      have h1 : j = j' := congrArg (fun q => q.1.1) h
      have h2 : t = t' := congrArg (fun q => q.2.1) h
      subst h1 h2
      rfl
    · rintro ⟨⟨j, hj⟩, t, ht⟩
      exact ⟨⟨⟨j, hlen ▸ hj⟩, ⟨t, by
        show t ∈ cidx E.mult (A.nodeChain (Gs[j]'(hlen ▸ hj)).id)
        rw [← hch j (hlen ▸ hj)]; exact ht⟩⟩, rfl⟩
  let φ := Equiv.ofBijective φ₀ hφ
  have hval : ∀ (u : ℕ → List ℕ → ℕ) (e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1])))
      (q : A.NodeCopy E.mult Gs), A.join E.mult env k u e (k + q.1) q.2.1 = e (φ q) := fun u e q =>
    join_at k u e _ (φ q).2.2
  have hcap : ∀ x x' : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
      ∑ e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1])),
        ∏ q : A.NodeCopy E.mult Gs, (tZ (E.dimv Gs[q.1].dim) (E.phase 0)
            [(e (φ q) : ℕ), A.seen k s x ⟨Gs[q.1].id, false, 0⟩ q.2.1] *
          (starRingEnd ℂ) (tZ (E.dimv Gs[q.1].dim) (E.phase 0)
            [(e (φ q) : ℕ), A.seen k s' x' ⟨Gs[q.1].id, false, 0⟩ q.2.1])) = A.caps E k Gs s s' x x' := by
    intro x x'
    let F : A.NodeCopy E.mult Gs → ℕ → ℂ := fun q v => tZ (E.dimv Gs[q.1].dim) (E.phase 0)
        [v, A.seen k s x ⟨Gs[q.1].id, false, 0⟩ q.2.1] * (starRingEnd ℂ) (tZ (E.dimv Gs[q.1].dim) (E.phase 0)
        [v, A.seen k s' x' ⟨Gs[q.1].id, false, 0⟩ q.2.1])
    have h1 : ∀ e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1])),
        ∏ q, F q (e (φ q)) = ∏ p, F (φ.symm p) (e p) := fun e => by
      rw [← Equiv.prod_comp φ fun p => F (φ.symm p) (e p)]
      exact Finset.prod_congr rfl fun q _ => by rw [Equiv.symm_apply_apply]
    show ∑ e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1])), ∏ q, F q (e (φ q)) = _
    rw [Finset.sum_congr rfl fun e _ => h1 e, prod_sum_pi fun p v => F (φ.symm p) v,
      ← Equiv.prod_comp φ fun p => ∑ v : Fin (E.dimv (A.portDim env[p.1])), F (φ.symm p) v]
    unfold caps
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Equiv.symm_apply_apply]
    have hn : Gs[q.1] ∈ Gs := List.getElem_mem q.1.2
    obtain ⟨k1, k2, k3, k4⟩ := H.kG _ hn
    have hA : Gs[q.1] ∈ A.nodes := H.nodes.mem_iff.2 (by simp [hn])
    have pi := side_mem hA false 0 (by show 0 < Gs[q.1].ins.length; rw [k3]; exact Nat.one_pos)
    have hd : A.portDim env[(φ q).1] = Gs[q.1].dim := by
      show A.portDim (env[q.1.1]'(by have := q.1.2; omega)) = _
      rw [hget _ q.1.2]
      show A.portDim ⟨Gs[q.1].id, true, 0⟩ = _
      rw [portDim_at hW.ids hA]
      show Gs[q.1].outs.getD 0 0 = _
      rw [k2]; rfl
    have hlt := H.seen_lt (E := E) hW s hs x pi (H.not_env (.inr rfl)) (t := q.2.1)
      (by unfold legChain; rw [H.tl _ (by simp) false, List.append_nil]; exact q.2.2)
    rw [portDim_at hW.ids hA] at hlt
    simp only [k3, Bool.false_eq_true, if_false, List.getD_cons_zero] at hlt
    rw [hd]
    exact trace_Z _ _ h0 _ _ hlt
  unfold traced
  have h2 : ∀ e : (q : A.EnvCopy E.mult env) → Fin (E.dimv (A.portDim env[q.1])),
      A.openEntry E E.mult (A.join E.mult env k s e) *
        (starRingEnd ℂ) (A.openEntry E E.mult (A.join E.mult env k s' e)) =
      ∑ x : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
      ∑ x' : (w : A.WireCopy E.mult) → Fin (E.dimv (A.wireDim w.1)),
        A.nodesProd E k Os s x * A.nodesProd E k Fs s x *
          (starRingEnd ℂ) (A.nodesProd E k Os s' x' * A.nodesProd E k Fs s' x') *
        ∏ q : A.NodeCopy E.mult Gs, (tZ (E.dimv Gs[q.1].dim) (E.phase 0)
            [(e (φ q) : ℕ), A.seen k s x ⟨Gs[q.1].id, false, 0⟩ q.2.1] *
          (starRingEnd ℂ) (tZ (E.dimv Gs[q.1].dim) (E.phase 0)
            [(e (φ q) : ℕ), A.seen k s' x' ⟨Gs[q.1].id, false, 0⟩ q.2.1])) := fun e => by
    rw [H.entry_sum hW E s hs e, H.entry_sum hW E s' hs' e, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [hval]
    rw [Finset.prod_mul_distrib, map_mul, map_prod]
    ring
  rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.mul_sum, hcap]

/-- The doubled diagram has the value of the trace at every count. -/
theorem evalD_doubled (H : Doubled A DD a k env Os Fs Gs c cp) (hW : WF A) (hD : WF DD) (E : Env)
    (s s' : ℕ → List ℕ → ℕ) (h0 : ∀ j, ex (E.phase 0 j) = 1)
    (hc : ∀ n ∈ Os, ∀ os is, val E id ⟨n.kind, os, is, n.dim, cp n⟩ =
      (starRingEnd ℂ) (val E id ⟨n.kind, os, is, n.dim, n.ph⟩))
    (hs : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      s i t < E.dimv (A.portDim A.bnd[i]))
    (hs' : ∀ i (hi : i < A.bnd.length), i < k → ∀ t ∈ cidx E.mult (A.legChain A.bnd[i]),
      s' i t < E.dimv (A.portDim A.bnd[i])) :
    DD.evalD E E.mult (beside a k s s') = A.traced E E.mult env k s s' := by
  rw [H.sum hW hD E E.mult s s' hc hs hs', H.traced_sum hW E s s' h0 hs hs']

end

end Diagram

end ArchytasZX
