/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.McxEng
import ArchytasZX.McxTof
import ArchytasZX.McxTofR
import ArchytasZX.Weights

/-!
# The mct V-chain equals its spec for every `n`

* `gext`: a gate's label map, injective (`gext_inj`), equal to `gmap` on the template labels.
* `gate_eval`, `gateR_eval`: each gate's entry is `tofE / 8`.
-/

namespace ArchytasZX

namespace McxEvery

open List McxFam McxEng

/-- A gate's label map: `gmap` below `30`, a shift from `30`. -/
def gext (T : List Node) (fin : ℕ → Bool) (out : ℕ → ℕ) (i0 i1 i2 base x : ℕ) : ℕ :=
  if x < 30 then gmap T fin out i0 i1 i2 base x else x + base + 30

/-- The gate parameters' side conditions. -/
structure GOk (T : List Node) (fin : ℕ → Bool) (out : ℕ → ℕ) (i0 i1 i2 base : ℕ) : Prop where
  hord : ∀ x < 30, x ≠ 3 → x ≠ 4 → x ≠ 5 → ¬(x < 3 ∧ fin x = true) → x ∈ order T fin
  hlen : (order T fin).length ≤ 27
  h01 : i0 ≠ i1
  h02 : i0 ≠ i2
  h12 : i1 ≠ i2
  hb0 : i0 < base
  hb1 : i1 < base
  hb2 : i2 < base
  hob : ∀ x < 3, fin x = true → out x < base ∧ out x ≠ i0 ∧ out x ≠ i1 ∧ out x ≠ i2
  hoi : ∀ x < 3, ∀ y < 3, fin x = true → fin y = true → out x = out y → x = y

theorem gext_inj {T : List Node} {fin : ℕ → Bool} {out : ℕ → ℕ} {i0 i1 i2 base : ℕ}
    (h : GOk T fin out i0 i1 i2 base) : Function.Injective (gext T fin out i0 i1 i2 base) := by
  have key : ∀ x < 30, x ≠ 3 → x ≠ 4 → x ≠ 5 → ¬(x < 3 ∧ fin x = true) →
      (order T fin).idxOf x < 27 := fun x hx a b c d =>
    lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (h.hord x hx a b c d)) h.hlen
  have hob := h.hob
  have := h.h01; have := h.h02; have := h.h12; have := h.hb0; have := h.hb1; have := h.hb2
  have hlt : ∀ x < 30, gmap T fin out i0 i1 i2 base x < base + 27 := by
    intro x hx
    unfold gmap
    by_cases x3 : x = 3; · rw [if_pos x3]; omega
    rw [if_neg x3]
    by_cases x4 : x = 4; · rw [if_pos x4]; omega
    rw [if_neg x4]
    by_cases x5 : x = 5; · rw [if_pos x5]; omega
    rw [if_neg x5]
    by_cases fx : x < 3 ∧ fin x = true
    · rw [if_pos fx]; have := hob x fx.1 fx.2; omega
    · rw [if_neg fx]; have := key x hx x3 x4 x5 fx; omega
  intro x y hxy
  by_cases hx : x < 30 <;> by_cases hy : y < 30
  rotate_left
  · unfold gext at hxy; rw [if_pos hx, if_neg hy] at hxy; have := hlt x hx; omega
  · unfold gext at hxy; rw [if_neg hx, if_pos hy] at hxy; have := hlt y hy; omega
  · unfold gext at hxy; rw [if_neg hx, if_neg hy] at hxy; omega
  unfold gext gmap at hxy
  simp only [hx, hy, ite_true, ite_false] at hxy
  · by_cases x3 : x = 3 <;> by_cases x4 : x = 4 <;> by_cases x5 : x = 5 <;>
      by_cases y3 : y = 3 <;> by_cases y4 : y = 4 <;> by_cases y5 : y = 5 <;>
      simp (config := {decide := true}) only [x3, x4, x5, y3, y4, y5, ite_true, ite_false] at hxy <;>
      (try omega)
    all_goals
      first
      | (by_cases fx : x < 3 ∧ fin x = true <;> by_cases fy : y < 3 ∧ fin y = true
         · rw [if_pos fx, if_pos fy] at hxy; exact h.hoi x fx.1 y fy.1 fx.2 fy.2 hxy
         · rw [if_pos fx, if_neg fy] at hxy
           have := hob x fx.1 fx.2; have := key y hy y3 y4 y5 fy; omega
         · rw [if_neg fx, if_pos fy] at hxy
           have := hob y fy.1 fy.2; have := key x hx x3 x4 x5 fx; omega
         · rw [if_neg fx, if_neg fy] at hxy
           exact (List.idxOf_inj (h.hord x hx x3 x4 x5 fx)).1 (by omega))
      | (by_cases fx : x < 3 ∧ fin x = true
         · rw [if_pos fx] at hxy; have := hob x fx.1 fx.2; omega
         · rw [if_neg fx] at hxy; have := key x hx x3 x4 x5 fx; omega)
      | (by_cases fy : y < 3 ∧ fin y = true
         · rw [if_pos fy] at hxy; have := hob y fy.1 fy.2; omega
         · rw [if_neg fy] at hxy; have := key y hy y3 y4 y5 fy; omega)

theorem gate_eq (T : List Node) (fin : ℕ → Bool) (out : ℕ → ℕ) (i0 i1 i2 base : ℕ)
    (hT : ∀ x ∈ labelsOf T, x < 30) :
    gate T fin out i0 i1 i2 base = T.map (Node.rename (gext T fin out i0 i1 i2 base)) := by
  unfold gate
  refine List.map_congr_left fun nd hn => ?_
  have hl : ∀ x ∈ nd.labels, x < 30 := fun x hx =>
    hT x (List.mem_flatMap.2 ⟨nd, hn, hx⟩)
  simp only [Node.rename, Node.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun x hx => ?_, List.map_congr_left fun x hx => ?_, trivial⟩
  · unfold gext; rw [if_pos (hl x (by simp [Node.labels, hx]))]
  · unfold gext; rw [if_pos (hl x (by simp [Node.labels, hx]))]

theorem labs_lt : ∀ x ∈ labelsOf McxTof2.N0.nodes, x < 30 := by decide

theorem labsR_lt : ∀ x ∈ labelsOf McxTofR2.N0.nodes, x < 30 := by decide

theorem gext_3 (T fin out i0 i1 i2 base) : gext T fin out i0 i1 i2 base 3 = i0 := by
  simp [gext, gmap]

theorem gext_4 (T fin out i0 i1 i2 base) : gext T fin out i0 i1 i2 base 4 = i1 := by
  simp [gext, gmap]

theorem gext_5 (T fin out i0 i1 i2 base) : gext T fin out i0 i1 i2 base 5 = i2 := by
  simp [gext, gmap]

/-- A compute gate's entry: `tofE / 8`. -/
theorem gate_eval (E : Env) {fin : ℕ → Bool} {out : ℕ → ℕ} {i0 i1 i2 base : ℕ}
    (h : GOk McxTof2.N0.nodes fin out i0 i1 i2 base) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j)
    (hint : ∀ x ∈ McxTof2.N0.int, labDim E (gext McxTof2.N0.nodes fin out i0 i1 i2 base x) = 2)
    (σ : ℕ → ℕ) (hσ : ∀ i < 6, σ (gext McxTof2.N0.nodes fin out i0 i1 i2 base i) < 2) :
    8 * eval E (McxTof2.N0.mapL (gext McxTof2.N0.nodes fin out i0 i1 i2 base)) σ =
      tofE (σ i0) (σ i1) (σ i2) (σ (gext McxTof2.N0.nodes fin out i0 i1 i2 base 0))
        (σ (gext McxTof2.N0.nodes fin out i0 i1 i2 base 1))
        (σ (gext McxTof2.N0.nodes fin out i0 i1 i2 base 2)) := by
  rw [McxTof.tof_eval E _ (gext_inj h) h0 hph hint σ hσ, gext_3, gext_4, gext_5]

/-- An uncompute gate's entry: `tofE / 8`. -/
theorem gateR_eval (E : Env) {fin : ℕ → Bool} {out : ℕ → ℕ} {i0 i1 i2 base : ℕ}
    (h : GOk McxTofR2.N0.nodes fin out i0 i1 i2 base) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTofR2.E.phase j)
    (hint : ∀ x ∈ McxTofR2.N0.int, labDim E (gext McxTofR2.N0.nodes fin out i0 i1 i2 base x) = 2)
    (σ : ℕ → ℕ) (hσ : ∀ i < 6, σ (gext McxTofR2.N0.nodes fin out i0 i1 i2 base i) < 2) :
    8 * eval E (McxTofR2.N0.mapL (gext McxTofR2.N0.nodes fin out i0 i1 i2 base)) σ =
      tofE (σ i0) (σ i1) (σ i2) (σ (gext McxTofR2.N0.nodes fin out i0 i1 i2 base 0))
        (σ (gext McxTofR2.N0.nodes fin out i0 i1 i2 base 1))
        (σ (gext McxTofR2.N0.nodes fin out i0 i1 i2 base 2)) := by
  rw [McxTofR.tofR_eval E _ (gext_inj h) h0 hph hint σ hσ, gext_3, gext_4, gext_5]

/-! ## The template orders -/

theorem ord_C : order McxTof2.N0.nodes (fun _ => false) = [6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 29, 1, 2] := by decide

theorem ord_T : order McxTof2.N0.nodes (fun x => x = 0 || x = 2) = [6, 7, 8, 9, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 1] := by decide

theorem ord_U0 : order McxTofR2.N0.nodes (fun _ => true) = [6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by decide

theorem ord_U : order McxTofR2.N0.nodes (fun x => x = 0 || x = 2) = [6, 7, 8, 9, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 1, 28, 29] := by decide

/-! ## Blocks -/

theorem reads_mul {A B : List ℕ} {f g : (ℕ → ℕ) → ℂ} (hf : Reads A f) (hg : Reads B g) :
    Reads (A ++ B) (fun τ => f τ * g τ) := fun τ τ' h => by
  show f τ * g τ = f τ' * g τ'
  rw [hf τ τ' fun x hx => h x (List.mem_append_left _ hx),
    hg τ τ' fun x hx => h x (List.mem_append_right _ hx)]

theorem reads_sumOver (D : ℕ → ℕ) (ls S : List ℕ) (f : (ℕ → ℕ) → ℂ) (hf : Reads S f) :
    Reads S (sumOver D ls f) := fun τ τ' h => sumOver_ext D ls S f hf τ τ' fun x hx _ => h x hx

theorem reads_prod {β : Type*} (cs : List β) (S : β → List ℕ) (F : β → (ℕ → ℕ) → ℂ)
    (h : ∀ c ∈ cs, Reads (S c) (F c)) :
    Reads (cs.flatMap S) (fun τ => (cs.map fun c => F c τ).prod) := by
  induction cs with
  | nil => intro τ τ' _; rfl
  | cons c cs ih =>
    intro τ τ' hτ
    simp only [List.map_cons, List.prod_cons]
    rw [h c List.mem_cons_self τ τ' fun x hx => hτ x (by simp [hx]),
      show (cs.map fun c => F c τ).prod = (cs.map fun c => F c τ').prod from
        ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) τ τ' fun x hx => hτ x (by
          simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx)]

/-- The entry of blocks of nodes, each summed over its own labels, times `g`. -/
theorem blocks_eval (E : Env) (bs : List (List Node × List ℕ)) (S : List ℕ)
    (g : (ℕ → ℕ) → ℂ) (hg : Reads S g) (hS : ∀ b ∈ bs, ∀ x ∈ S, x ∉ b.2)
    (hd : bs.Pairwise fun b c => (∀ x ∈ labelsOf b.1, x ∉ c.2) ∧ (∀ x ∈ labelsOf c.1, x ∉ b.2))
    (σ : ℕ → ℕ) :
    sumOver (labDim E) (bs.flatMap Prod.snd) (fun τ => g τ * prodVal E (bs.flatMap Prod.fst) τ) σ =
      g σ * (bs.map fun b => sumOver (labDim E) b.2 (prodVal E b.1) σ).prod := by
  induction bs generalizing S g σ with
  | nil => simp [sumOver, prodVal]
  | cons b rest ih =>
    obtain ⟨hb, hr⟩ := List.pairwise_cons.1 hd
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    rw [sumOver_append]
    have e1 : ∀ τ, g τ * prodVal E (b.1 ++ rest.flatMap Prod.fst) τ =
        (g τ * prodVal E b.1 τ) * prodVal E (rest.flatMap Prod.fst) τ := fun τ => by
      rw [prodVal_append]; ring
    simp only [e1]
    have ih' := fun τ => ih (S ++ labelsOf b.1) (fun τ => g τ * prodVal E b.1 τ)
      (reads_mul hg (prodVal_reads E b.1))
      (fun c hc x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hS c (List.mem_cons_of_mem _ hc) x hx
        · exact (hb c hc).1 x hx) hr τ
    rw [sumOver_congr _ _ _ (fun τ => (g τ * (rest.map fun c =>
        sumOver (labDim E) c.2 (prodVal E c.1) τ).prod) * prodVal E b.1 τ) σ
        (fun τ _ _ => by rw [ih' τ]; ring)]
    rw [sumOver_const_mul _ _ (S ++ rest.flatMap fun c => labelsOf c.1) _ _
      (reads_mul hg (reads_prod rest (fun c => labelsOf c.1) _ fun c _ =>
        reads_sumOver _ _ _ _ (prodVal_reads E c.1)))
      (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hS b List.mem_cons_self x hx
        · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
          exact (hb c hc).2 x hxc)]
    ring

/-! ## The gate list -/

/-- A gate: template nodes and summed labels, pinned outputs, inputs, first fresh label. -/
structure Gt where
  T : List Node
  tint : List ℕ
  fin : ℕ → Bool
  out : ℕ → ℕ
  i0 : ℕ
  i1 : ℕ
  i2 : ℕ
  base : ℕ

namespace Gt

/-- The label map. -/
def f (G : Gt) : ℕ → ℕ := gext G.T G.fin G.out G.i0 G.i1 G.i2 G.base

/-- The nodes. -/
def nodes (G : Gt) : List Node := gate G.T G.fin G.out G.i0 G.i1 G.i2 G.base

/-- The summed labels. -/
def int (G : Gt) : List ℕ := G.tint.map G.f

/-- The number of fresh labels. -/
def len (G : Gt) : ℕ := (order G.T G.fin).length

/-- The entry `tofE` at `τ`. -/
def tof (G : Gt) (τ : ℕ → ℕ) : ℂ :=
  tofE (τ G.i0) (τ G.i1) (τ G.i2) (τ (G.f 0)) (τ (G.f 1)) (τ (G.f 2))

theorem int_eq (G : Gt)
    (h : ∀ x ∈ G.tint, x < 30 ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 5 ∧ ¬(x < 3 ∧ G.fin x = true)) :
    G.int = (G.tint.map fun x => (order G.T G.fin).idxOf x).map (G.base + ·) := by
  unfold int
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
  simp only [f, gext, gmap, Function.comp, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

end Gt

/-- Compute gate `g`. -/
def cG (n g : ℕ) : Gt :=
  ⟨McxTof2.N0.nodes, McxTof2.N0.int, fun _ => false, id, if g = 0 then 2 * n - 1 else 2 * n + g,
    if g = 0 then 2 * n else cb n (g - 1) + 26, 3 * n + g, cb n g⟩

/-- The target gate. -/
def tG (n : ℕ) : Gt :=
  ⟨McxTof2.N0.nodes, McxTof2.N0.int, fun x => x = 0 || x = 2,
    fun x => if x = 0 then n - 1 else n, 3 * n - 2, cb n (n - 3) + 26, 3 * n - 1, lb n⟩

/-- Uncompute gate `k`. -/
def uG (n k : ℕ) : Gt :=
  ⟨McxTofR2.N0.nodes, McxTofR2.N0.int, if k = 0 then (fun _ => true) else (fun x => x = 0 || x = 2),
    if k = 0 then (fun x => if x = 2 then n + 1 else x) else (fun x => if x = 0 then k + 1 else n + 1 + k),
    cb n k + 23, cb n k + 25, if k + 3 = n then lb n + 24 else ub n (k + 1) + 22, ub n k⟩

/-- The gates in order. -/
def gl (n : ℕ) : List Gt :=
  (range (n - 2)).map (cG n) ++ [tG n] ++ (range (n - 2)).reverse.map (uG n)

theorem cg_eq (n g : ℕ) : cg n g = (cG n g).nodes := by
  unfold cg cG Gt.nodes
  by_cases h : g = 0
  · subst h; rfl
  · simp only [h, if_false]

theorem tg_eq (n : ℕ) : tg n = (tG n).nodes := rfl

theorem rg_eq (n k : ℕ) : rg n k = (uG n k).nodes := by
  unfold rg uG Gt.nodes
  by_cases h0 : k = 0
  · subst h0
    have : (n = 3) = (0 + 3 = n) := propext ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [if_true, this]
  · have : (k = n - 3) = (k + 3 = n) := propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [h0, if_false, this]

theorem engL_nodes (n : ℕ) : (engL n).nodes = initN n (3 * n) ++ (gl n).flatMap Gt.nodes := by
  simp only [engL, gl, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [show cg n = fun g => (cG n g).nodes from funext (cg_eq n),
    show rg n = fun k => (uG n k).nodes from funext (rg_eq n), tg_eq]

theorem cG_f (n g : ℕ) : (cG n g).f 0 = cb n g + 23 ∧ (cG n g).f 1 = cb n g + 25 ∧
    (cG n g).f 2 = cb n g + 26 := by
  simp [Gt.f, cG, gext, gmap, ord_C]

theorem tG_f (n : ℕ) : (tG n).f 0 = n - 1 ∧ (tG n).f 1 = lb n + 24 ∧ (tG n).f 2 = n := by
  simp [Gt.f, tG, gext, gmap, ord_T]

theorem uG_f (n k : ℕ) (hk : k ≠ 0) : (uG n k).f 0 = k + 1 ∧ (uG n k).f 1 = ub n k + 22 ∧
    (uG n k).f 2 = n + 1 + k := by
  simp [Gt.f, uG, gext, gmap, ord_U, hk]

theorem uG0_f (n : ℕ) : (uG n 0).f 0 = 0 ∧ (uG n 0).f 1 = 1 ∧ (uG n 0).f 2 = n + 1 := by
  simp [Gt.f, uG, gext, gmap]

theorem cG_int (n g : ℕ) : (cG n g).int = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 24].map (cb n g + ·) := by
  rw [Gt.int_eq _ (by simp only [cG]; decide)]
  simp only [cG, ord_C]
  rfl

theorem tG_int (n : ℕ) : (tG n).int = (range 24).map (lb n + ·) := by
  rw [Gt.int_eq _ (by simp only [tG]; decide)]
  simp only [tG, ord_T]
  rfl

theorem uG_int (n k : ℕ) (hk : k ≠ 0) : (uG n k).int = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24].map (ub n k + ·) := by
  rw [Gt.int_eq _ (by simp only [uG, hk, if_false]; decide)]
  simp only [uG, hk, if_false, ord_U]
  rfl

theorem uG0_int (n : ℕ) : (uG n 0).int = (range 24).map (ub n 0 + ·) := by
  rw [Gt.int_eq _ (by simp only [uG, if_true]; decide)]
  simp only [uG, if_true, ord_U0]
  rfl

/-! ## Gate entries -/

/-- The environment's side conditions. -/
structure EOk (E : Env) (n : ℕ) : Prop where
  hdim : ∀ j ≤ n, E.dimv j = 2 ^ (j + 1)
  hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j
  hφ : ∀ m, E.phase 3 m = if m = 2 ^ (n + 1) - 1 then 1 / 2 else 0
  hL : ∀ l < rb n, labDim E l = 2
  hD : ∀ l ∈ P n (rb n), labDim E l = pdim n (rb n) l
  hD2 : labDim E (rb n) = 2 ∧ labDim E (rb n + 2 * n + 2) = 2 ∧ labDim E (rb n + 2 * n + 3) = 2

theorem phR : McxTofR2.E.phase = McxTof2.E.phase := rfl

theorem mem_gl {n : ℕ} {G : Gt} : G ∈ gl n ↔
    (∃ g < n - 2, G = cG n g) ∨ G = tG n ∨ ∃ k < n - 2, G = uG n k := by
  simp only [gl, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse,
    List.mem_singleton]
  constructor
  · rintro ((⟨g, hg, rfl⟩ | rfl) | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨g, hg, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  · rintro (⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl ⟨g, hg, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨k, hk, rfl⟩

theorem cG_ok {n g : ℕ} (hn : 3 ≤ n) :
    GOk (cG n g).T (cG n g).fin (cG n g).out (cG n g).i0 (cG n g).i1 (cG n g).i2 (cG n g).base where
  hord := by simp only [cG, ord_C]; intro x hx; interval_cases x <;> simp
  hlen := by simp only [cG, ord_C]; decide
  h01 := by simp only [cG, cb]; split_ifs <;> omega
  h02 := by simp only [cG, cb]; split_ifs <;> omega
  h12 := by simp only [cG, cb]; split_ifs <;> omega
  hb0 := by simp only [cG, cb]; split_ifs <;> omega
  hb1 := by simp only [cG, cb]; split_ifs <;> omega
  hb2 := by simp only [cG, cb]; omega
  hob := by simp [cG]
  hoi := by simp [cG]

theorem tG_ok {n : ℕ} (hn : 3 ≤ n) :
    GOk (tG n).T (tG n).fin (tG n).out (tG n).i0 (tG n).i1 (tG n).i2 (tG n).base where
  hord := by simp only [tG, ord_T]; intro x hx; interval_cases x <;> simp
  hlen := by simp only [tG, ord_T]; decide
  h01 := by simp only [tG, cb]; omega
  h02 := by simp only [tG, cb]; omega
  h12 := by simp only [tG, cb]; omega
  hb0 := by simp only [tG, lb, cb]; omega
  hb1 := by simp only [tG, lb, cb]; omega
  hb2 := by simp only [tG, lb, cb]; omega
  hob := by
    intro x hx hf; simp only [tG] at hf ⊢
    interval_cases x <;> simp at hf ⊢ <;> simp only [lb, cb] <;> omega
  hoi := by
    intro x hx y hy hfx hfy; simp only [tG] at hfx hfy ⊢
    interval_cases x <;> interval_cases y <;> simp at hfx hfy ⊢ <;> omega

theorem uG_ok {n k : ℕ} (hn : 3 ≤ n) (hk : k < n - 2) :
    GOk (uG n k).T (uG n k).fin (uG n k).out (uG n k).i0 (uG n k).i1 (uG n k).i2 (uG n k).base := by
  by_cases h0 : k = 0
  · subst h0
    exact {
      hord := by simp only [uG, if_true, ord_U0]; intro x hx; interval_cases x <;> simp
      hlen := by simp only [uG, if_true, ord_U0]; decide
      h01 := by simp only [uG]; omega
      h02 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      h12 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      hb0 := by simp only [uG, ub, lb, cb]; omega
      hb1 := by simp only [uG, ub, lb, cb]; omega
      hb2 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      hob := by
        intro x hx _; simp only [uG, if_true, ub, lb, cb]
        interval_cases x <;> simp <;> by_cases h3 : 3 = n <;> simp only [h3, if_true, if_false] <;> omega
      hoi := by
        intro x hx y hy _ _; simp only [uG, if_true]
        interval_cases x <;> interval_cases y <;> simp <;> omega }
  · exact {
      hord := by simp only [uG, h0, if_false, ord_U]; intro x hx; interval_cases x <;> simp
      hlen := by simp only [uG, h0, if_false, ord_U]; decide
      h01 := by simp only [uG]; omega
      h02 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      h12 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      hb0 := by simp only [uG, ub, lb, cb]; omega
      hb1 := by simp only [uG, ub, lb, cb]; omega
      hb2 := by simp only [uG, ub, lb, cb]; split_ifs <;> omega
      hob := by
        intro x hx hf; simp only [uG, h0, if_false] at hf ⊢
        interval_cases x <;> simp at hf ⊢ <;> split_ifs <;> simp only [ub, lb, cb] <;> omega
      hoi := by
        intro x hx y hy hfx hfy; simp only [uG, h0, if_false] at hfx hfy ⊢
        interval_cases x <;> interval_cases y <;> simp at hfx hfy ⊢ <;> omega }

theorem gt_val2 (E : Env) (G : Gt) (hT : G.T = McxTof2.N0.nodes) (hI : G.tint = McxTof2.N0.int)
    (hok : GOk G.T G.fin G.out G.i0 G.i1 G.i2 G.base) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j) (hint : ∀ x ∈ G.int, labDim E x = 2)
    (τ : ℕ → ℕ) (hτ : ∀ i < 6, τ (G.f i) < 2) :
    8 * sumOver (labDim E) G.int (prodVal E G.nodes) τ = G.tof τ := by
  obtain ⟨T, tint, fin, out, i0, i1, i2, base⟩ := G
  simp only at hT hI hok
  subst hT hI
  have := gate_eval E hok h0 hph (fun x hx => hint _ (List.mem_map_of_mem hx)) τ hτ
  unfold eval Net.mapL at this
  rw [← gate_eq _ _ _ _ _ _ _ labs_lt] at this
  exact this

theorem gt_valR (E : Env) (G : Gt) (hT : G.T = McxTofR2.N0.nodes) (hI : G.tint = McxTofR2.N0.int)
    (hok : GOk G.T G.fin G.out G.i0 G.i1 G.i2 G.base) (h0 : E.dimv 0 = 2)
    (hph : ∀ j ≤ 2, E.phase j = McxTof2.E.phase j) (hint : ∀ x ∈ G.int, labDim E x = 2)
    (τ : ℕ → ℕ) (hτ : ∀ i < 6, τ (G.f i) < 2) :
    8 * sumOver (labDim E) G.int (prodVal E G.nodes) τ = G.tof τ := by
  obtain ⟨T, tint, fin, out, i0, i1, i2, base⟩ := G
  simp only at hT hI hok
  subst hT hI
  have := gateR_eval E hok h0 (by rw [phR]; exact hph) (fun x hx => hint _ (List.mem_map_of_mem hx))
    τ hτ
  unfold eval Net.mapL at this
  rw [← gate_eq _ _ _ _ _ _ _ labsR_lt] at this
  exact this

theorem gl_int_lt {n : ℕ} (hn : 3 ≤ n) {G : Gt} (hG : G ∈ gl n) : ∀ x ∈ G.int, x < rb n := by
  intro x hx
  rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · rw [cG_int] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have : j < 25 := by simp at hj; omega
    simp only [rb, ub, lb, cb]; omega
  · rw [tG_int] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp at hj; simp only [rb, ub, lb, cb]; omega
  · by_cases h0 : k = 0
    · subst h0; rw [uG0_int] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      simp at hj; simp only [rb]; omega
    · rw [uG_int n k h0] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have : j < 25 := by simp at hj; omega
      simp only [rb, ub, lb, cb]; omega

/-- Each gate's entry: `tofE / 8`. -/
theorem gt_val (E : Env) {n : ℕ} (hn : 3 ≤ n) (hE : EOk E n) {G : Gt} (hG : G ∈ gl n)
    (τ : ℕ → ℕ) (hτ : ∀ i < 6, τ (G.f i) < 2) :
    8 * sumOver (labDim E) G.int (prodVal E G.nodes) τ = G.tof τ := by
  have h0 : E.dimv 0 = 2 := by rw [hE.hdim 0 (by omega)]; rfl
  have hint : ∀ x ∈ G.int, labDim E x = 2 := fun x hx => hE.hL x (gl_int_lt hn hG x hx)
  rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · exact gt_val2 E _ rfl rfl (cG_ok hn) h0 hE.hph hint τ hτ
  · exact gt_val2 E _ rfl rfl (tG_ok hn) h0 hE.hph hint τ hτ
  · exact gt_valR E _ rfl rfl (uG_ok hn hk) h0 hE.hph hint τ hτ

end McxEvery

end ArchytasZX
