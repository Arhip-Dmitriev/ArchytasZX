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
* `mct_every`: `8 ^ (2n - 3) • engL n = engR n` for `n ≥ 3` in any env meeting `EOk`.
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

/-! ## The label layout -/

/-- A gate's fresh labels. -/
def Gt.blk (G : Gt) : List ℕ := range' G.base G.len

/-- A gate's fresh labels outside its summed ones. -/
def Gt.wires (G : Gt) : List ℕ := G.blk.filter (· ∉ G.int)

/-- Consecutive fresh blocks from `s` to `e`. -/
def chainTo : List Gt → ℕ → ℕ → Prop
  | [], s, e => s = e
  | G :: r, s, e => G.base = s ∧ chainTo r (s + G.len) e

theorem chainTo_flat : ∀ (gs : List Gt) (s e : ℕ), chainTo gs s e →
    s ≤ e ∧ gs.flatMap Gt.blk = range' s (e - s)
  | [], s, e, h => by simp only [chainTo] at h; subst h; simp
  | G :: r, s, e, ⟨h1, h2⟩ => by
    obtain ⟨h3, h4⟩ := chainTo_flat r _ _ h2
    refine ⟨by omega, ?_⟩
    rw [List.flatMap_cons, h4, Gt.blk, h1, show e - s = G.len + (e - (s + G.len)) by omega,
      List.range'_append_1]

theorem chainTo_append : ∀ (a b : List Gt) (s m e : ℕ), chainTo a s m → chainTo b m e →
    chainTo (a ++ b) s e
  | [], b, s, m, e, h1, h2 => by simp only [chainTo] at h1; subst h1; exact h2
  | G :: r, b, s, m, e, ⟨h1, h2⟩, h3 => ⟨h1, chainTo_append r b _ m e h2 h3⟩

theorem cG_len (n g : ℕ) : (cG n g).len = 27 := by simp [Gt.len, cG, ord_C]

theorem tG_len (n : ℕ) : (tG n).len = 25 := by simp [Gt.len, tG, ord_T]

theorem uG_len (n k : ℕ) (hk : k ≠ 0) : (uG n k).len = 25 := by simp [Gt.len, uG, ord_U, hk]

theorem uG0_len (n : ℕ) : (uG n 0).len = 24 := by simp [Gt.len, uG, ord_U0]

theorem chain_c (n : ℕ) : ∀ m, chainTo ((range m).map (cG n)) (cb n 0) (cb n m)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    refine chainTo_append _ _ _ _ _ (chain_c n m) ⟨rfl, ?_⟩
    show _ = _; rw [cG_len]; simp only [cb]; ring

theorem chain_u (n : ℕ) (hn : 3 ≤ n) : ∀ m, 1 ≤ m → m ≤ n - 2 →
    chainTo ((range m).reverse.map (uG n)) (ub n (m - 1)) (rb n)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => ⟨rfl, by show _ = _; rw [uG0_len]; rfl⟩
  | m + 2, _, hm => by
    rw [List.range_succ, List.reverse_append, List.map_append]
    refine ⟨rfl, ?_⟩
    have := chain_u n hn (m + 1) (by omega) (by omega)
    rw [uG_len n _ (by omega)]
    convert this using 2
    · rfl
    · show ub n (m + 1) + 25 = ub n m
      simp only [ub]; omega

theorem gl_chain {n : ℕ} (hn : 3 ≤ n) : chainTo (gl n) (cb n 0) (rb n) := by
  unfold gl
  refine chainTo_append _ _ _ (ub n (n - 3)) _ (chainTo_append _ _ _ (cb n (n - 2)) _
    (chain_c n _) ⟨rfl, ?_⟩) ?_
  · show _ = _; rw [tG_len]; simp only [ub, lb]; omega
  · convert chain_u n hn (n - 2) (by omega) le_rfl using 2

theorem int_range (n : ℕ) (hn : 3 ≤ n) :
    (engL n).int = range' (3 * n) (n - 2) ++ (gl n).flatMap Gt.blk := by
  obtain ⟨h1, h2⟩ := chainTo_flat _ _ _ (gl_chain hn)
  rw [h2]
  show range' (3 * n) (rb n - 3 * n) = _
  rw [show rb n - 3 * n = (n - 2) + (rb n - cb n 0) by simp only [cb] at h1 ⊢; omega,
    show cb n 0 = 3 * n + (n - 2) by simp only [cb]; omega, List.range'_append_1]

theorem blk_perm_of (G : Gt) (J : List ℕ) (hI : G.int = J.map (G.base + ·)) (hJ : J.Nodup)
    (hl : ∀ j ∈ J, j < G.len) : G.blk.Perm (G.wires ++ G.int) := by
  have hn : G.int.Nodup := by rw [hI]; exact hJ.map (add_right_injective _)
  have hs : ∀ x ∈ G.int, x ∈ G.blk := fun x hx => by
    rw [hI] at hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp only [Gt.blk, List.mem_range'_1]; have := hl j hj; omega
  refine (List.filter_append_perm (fun x => decide (x ∉ G.int)) G.blk).symm.trans
    (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range') hn).2 fun x => ?_
  simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

theorem wires_of (G : Gt) (J : List ℕ) (hI : G.int = J.map (G.base + ·)) :
    G.wires = ((range G.len).filter fun j => j ∉ J).map (G.base + ·) := by
  unfold Gt.wires Gt.blk
  rw [hI, List.range'_eq_map_range, List.filter_map, List.map_inj_left.2 (fun _ _ => rfl)]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp, List.mem_map, add_right_inj, exists_eq_right, decide_not]

theorem cG_wires (n g : ℕ) : (cG n g).wires = [cb n g + 23, cb n g + 25, cb n g + 26] := by
  rw [wires_of _ _ (cG_int n g), cG_len]; rfl

theorem tG_wires (n : ℕ) : (tG n).wires = [lb n + 24] := by
  rw [wires_of _ _ (tG_int n), tG_len]; rfl

theorem uG_wires (n k : ℕ) (hk : k ≠ 0) : (uG n k).wires = [ub n k + 22] := by
  rw [wires_of _ _ (uG_int n k hk), uG_len n k hk]; rfl

theorem uG0_wires (n : ℕ) : (uG n 0).wires = [] := by
  rw [wires_of _ _ (uG0_int n), uG0_len]; rfl

theorem blk_perm {n : ℕ} {G : Gt} (hG : G ∈ gl n) : G.blk.Perm (G.wires ++ G.int) := by
  rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · exact blk_perm_of _ _ (cG_int n g) (by decide) (by rw [cG_len]; decide)
  · exact blk_perm_of _ _ (tG_int n) (by decide) (by rw [tG_len]; decide)
  · by_cases h0 : k = 0
    · subst h0; exact blk_perm_of _ _ (uG0_int n) (by decide) (by rw [uG0_len]; decide)
    · exact blk_perm_of _ _ (uG_int n k h0) (by decide) (by rw [uG_len n k h0]; decide)

theorem flatMap_perm_app {β : Type*} (l : List β) (a b : β → List ℕ) :
    (l.flatMap fun x => a x ++ b x).Perm (l.flatMap a ++ l.flatMap b) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact (ih.append_left (b x)).trans (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm)

/-- The wire labels: ancilla inits and gate wires. -/
def W (n : ℕ) : List ℕ := range' (3 * n) (n - 2) ++ (gl n).flatMap Gt.wires

theorem int_perm {n : ℕ} (hn : 3 ≤ n) :
    (engL n).int.Perm (W n ++ (gl n).flatMap Gt.int) := by
  rw [int_range n hn, W, List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact (List.Perm.flatMap_left _ fun G hG => blk_perm hG).trans (flatMap_perm_app _ _ _)

/-! ## Disjointness -/

theorem lab_cases (G : Gt) (hok : GOk G.T G.fin G.out G.i0 G.i1 G.i2 G.base)
    (hT : ∀ x ∈ labelsOf G.T, x < 30) {x : ℕ} (hx : x ∈ labelsOf G.nodes) :
    x = G.i0 ∨ x = G.i1 ∨ x = G.i2 ∨ (∃ y < 3, G.fin y = true ∧ x = G.out y) ∨ x ∈ G.blk := by
  unfold Gt.nodes at hx
  rw [gate_eq _ _ _ _ _ _ _ hT] at hx
  obtain ⟨nd', hnd', hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hnd'
  have hl : ∀ y ∈ nd.labels, y ∈ labelsOf G.T := fun y hy => List.mem_flatMap.2 ⟨nd, hnd, hy⟩
  have : x ∈ nd.labels.map (gext G.T G.fin G.out G.i0 G.i1 G.i2 G.base) := by
    simpa [Node.labels, Node.rename] using hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
  have hy30 := hT y (hl y hy)
  unfold gext gmap
  rw [if_pos hy30]
  by_cases y3 : y = 3; · simp [y3]
  by_cases y4 : y = 4; · simp [y4]
  by_cases y5 : y = 5; · simp [y5]
  simp only [y3, y4, y5, if_false]
  by_cases fy : y < 3 ∧ G.fin y = true
  · rw [if_pos fy]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, fy.1, fy.2, rfl⟩)))
  · rw [if_neg fy]
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    simp only [Gt.blk, Gt.len, List.mem_range'_1]
    have := List.idxOf_lt_length_iff.2 (hok.hord y hy30 y3 y4 y5 fy)
    omega

theorem mem_W_wire {n : ℕ} {G : Gt} (hG : G ∈ gl n) {x : ℕ} (hx : x ∈ G.wires) : x ∈ W n :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨G, hG, hx⟩)

theorem cG_mem {n g : ℕ} (hg : g < n - 2) : cG n g ∈ gl n :=
  mem_gl.2 (Or.inl ⟨g, hg, rfl⟩)

theorem uG_mem {n k : ℕ} (hk : k < n - 2) : uG n k ∈ gl n :=
  mem_gl.2 (Or.inr (Or.inr ⟨k, hk, rfl⟩))

theorem init_W {n i : ℕ} (hi : i < n - 2) : 3 * n + i ∈ W n :=
  List.mem_append_left _ (by simp only [List.mem_range'_1]; omega)

/-- Every gate label is summed in the gate, a wire, or a boundary label. -/
theorem lab_W {n : ℕ} (hn : 3 ≤ n) {G : Gt} (hG : G ∈ gl n) {x : ℕ}
    (hx : x ∈ labelsOf G.nodes) : x ∈ G.int ∨ x ∈ W n ∨ x < 3 * n := by
  have blk : x ∈ G.blk → x ∈ G.int ∨ x ∈ W n := fun h => by
    rcases List.mem_append.1 ((blk_perm hG).mem_iff.1 h) with h | h
    · exact Or.inr (mem_W_wire hG h)
    · exact Or.inl h
  rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · rcases lab_cases _ (cG_ok hn) labs_lt hx with h | h | h | ⟨y, _, hy, _⟩ | h
    · simp only [cG] at h; split_ifs at h <;> omega
    · simp only [cG] at h; split_ifs at h with h0
      · omega
      · refine Or.inr (Or.inl (h ▸ mem_W_wire (cG_mem (g := g - 1) (by omega)) ?_))
        rw [cG_wires]; simp
    · simp only [cG] at h; exact Or.inr (Or.inl (h ▸ init_W hg))
    · simp [cG] at hy
    · exact (blk h).elim Or.inl (fun h => Or.inr (Or.inl h))
  · rcases lab_cases _ (tG_ok hn) labs_lt hx with h | h | h | ⟨y, hy3, _, h⟩ | h
    · simp only [tG] at h; omega
    · simp only [tG] at h
      refine Or.inr (Or.inl (h ▸ mem_W_wire (cG_mem (n := n) (g := n - 3) (by omega)) ?_))
      rw [cG_wires]; simp
    · simp only [tG] at h; omega
    · simp only [tG] at h; split_ifs at h <;> omega
    · exact (blk h).elim Or.inl (fun h => Or.inr (Or.inl h))
  · rcases lab_cases _ (uG_ok hn hk) labsR_lt hx with h | h | h | ⟨y, hy3, _, h⟩ | h
    · simp only [uG] at h
      refine Or.inr (Or.inl (h ▸ mem_W_wire (cG_mem hk) ?_))
      rw [cG_wires]; simp
    · simp only [uG] at h
      refine Or.inr (Or.inl (h ▸ mem_W_wire (cG_mem hk) ?_))
      rw [cG_wires]; simp
    · simp only [uG] at h
      split_ifs at h with h3
      · refine Or.inr (Or.inl (h ▸ mem_W_wire (mem_gl.2 (Or.inr (Or.inl rfl))) ?_))
        rw [tG_wires]; simp
      · refine Or.inr (Or.inl (h ▸ mem_W_wire (uG_mem (n := n) (k := k + 1) (by omega)) ?_))
        rw [uG_wires n _ (by omega)]; simp
    · simp only [uG] at h; split_ifs at h <;> (dsimp only at h; split_ifs at h <;> omega)
    · exact (blk h).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- The V-chain's entry as a sum over the wires of the inits times the gate entries. -/
theorem engL_sum {n : ℕ} (hn : 3 ≤ n) (E : Env) (σ : ℕ → ℕ) :
    eval E (engL n) σ = sumOver (labDim E) (W n) (fun τ => prodVal E (initN n (3 * n)) τ *
      ((gl n).map fun G => sumOver (labDim E) G.int (prodVal E G.nodes) τ).prod) σ := by
  have hnd : (W n ++ (gl n).flatMap Gt.int).Nodup :=
    (int_perm hn).nodup_iff.1 (by show (range' _ _).Nodup; exact List.nodup_range')
  have hWI := List.disjoint_of_nodup_append hnd
  have hI := (List.nodup_append'.1 hnd).2.1
  have hpw := (List.nodup_flatMap.1 hI).2
  have hge : ∀ G ∈ gl n, ∀ x ∈ G.int, 3 * n ≤ x := fun G hG x hx => by
    have : x ∈ (engL n).int := (int_perm hn).mem_iff.2
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨G, hG, hx⟩))
    simp only [engL, List.mem_range'_1] at this; omega
  have hIW : ∀ G ∈ gl n, ∀ x ∈ G.int, x ∉ W n := fun G hG x hx hw =>
    hWI hw (List.mem_flatMap.2 ⟨G, hG, hx⟩)
  unfold eval
  rw [sumOver_perm _ (int_perm hn), sumOver_append, engL_nodes]
  refine sumOver_congr _ _ _ _ _ fun τ _ _ => ?_
  have e1 : (gl n).flatMap Gt.int = ((gl n).map fun G => (G.nodes, G.int)).flatMap Prod.snd := by
    rw [List.flatMap_map]
  have e2 : (gl n).flatMap Gt.nodes = ((gl n).map fun G => (G.nodes, G.int)).flatMap Prod.fst := by
    rw [List.flatMap_map]
  rw [e1, e2, show prodVal E (initN n (3 * n) ++ ((gl n).map fun G => (G.nodes, G.int)).flatMap
      Prod.fst) = fun ρ => prodVal E (initN n (3 * n)) ρ * prodVal E
      (((gl n).map fun G => (G.nodes, G.int)).flatMap Prod.fst) ρ from
      funext fun ρ => prodVal_append E _ _ ρ]
  rw [blocks_eval E _ (labelsOf (initN n (3 * n))) _ (prodVal_reads E _)]
  · rw [List.map_map]; rfl
  · intro bc hbc x hx
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hbc
    have hxW : x ∈ W n := by
      simp only [labelsOf, initN, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
      simp only [Node.labels, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
      subst hx; exact init_W hi
    exact fun h => hIW G hG x h hxW
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {G G'} hG hG' hdis => ⟨fun x hx hx' => ?_, fun x hx hx' => ?_⟩
    · rcases lab_W hn hG hx with h | h | h
      · exact hdis h hx'
      · exact hIW G' hG' x hx' h
      · have := hge G' hG' x hx'; omega
    · rcases lab_W hn hG' hx with h | h | h
      · exact hdis hx' h
      · exact hIW G hG x hx' h
      · have := hge G hG x hx'; omega

/-! ## Values -/

theorem init_val (E : Env) (h0 : E.dimv 0 = 2) (hp : E.phase 0 = fun _ => 0) (τ : ℕ → ℕ) (o : ℕ)
    (ho : τ o < 2) :
    val E τ ⟨.X, [o], [], 0, 0⟩ = if τ o = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  simp only [val, tX, h0, hp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ex_zero, fou, mul_one, one_mul]
  interval_cases h : τ o
  · simp only [if_true]; field_simp
    simp only [Nat.cast_ofNat]
    rw [show ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 by rw [← sq, hr]]; norm_num
  · simp only [om_two', if_neg one_ne_zero]; field_simp; norm_num
theorem tofE_one (x y a x' y' a' : ℕ) : tofE x y a x' y' a' = 1 ↔
    x' = x ∧ y' = y ∧ a' = (if x = 1 ∧ y = 1 then 1 - a else a) := by
  unfold tofE
  by_cases h : x' = x ∧ y' = y ∧ a' = (if x = 1 ∧ y = 1 then 1 - a else a)
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun e => absurd e zero_ne_one, fun e => absurd e h⟩

theorem tof_01 (G : Gt) (τ : ℕ → ℕ) : G.tof τ = if G.tof τ = 1 then 1 else 0 := by
  unfold Gt.tof tofE; split_ifs <;> simp_all

theorem cG_tof (n g : ℕ) (τ : ℕ → ℕ) : (cG n g).tof τ =
    tofE (τ (if g = 0 then 2 * n - 1 else 2 * n + g)) (τ (if g = 0 then 2 * n else cb n (g - 1) + 26))
      (τ (3 * n + g)) (τ (cb n g + 23)) (τ (cb n g + 25)) (τ (cb n g + 26)) := by
  obtain ⟨h0, h1, h2⟩ := cG_f n g
  simp only [Gt.tof, h0, h1, h2]; rfl

theorem tG_tof (n : ℕ) (τ : ℕ → ℕ) : (tG n).tof τ =
    tofE (τ (3 * n - 2)) (τ (cb n (n - 3) + 26)) (τ (3 * n - 1)) (τ (n - 1)) (τ (lb n + 24)) (τ n) := by
  obtain ⟨h0, h1, h2⟩ := tG_f n
  simp only [Gt.tof, h0, h1, h2]; rfl

theorem uG_tof (n k : ℕ) (hk : k ≠ 0) (τ : ℕ → ℕ) : (uG n k).tof τ =
    tofE (τ (cb n k + 23)) (τ (cb n k + 25)) (τ (if k + 3 = n then lb n + 24 else ub n (k + 1) + 22))
      (τ (k + 1)) (τ (ub n k + 22)) (τ (n + 1 + k)) := by
  obtain ⟨h0, h1, h2⟩ := uG_f n k hk
  simp only [Gt.tof, h0, h1, h2]; rfl

theorem uG0_tof (n : ℕ) (τ : ℕ → ℕ) : (uG n 0).tof τ =
    tofE (τ (cb n 0 + 23)) (τ (cb n 0 + 25)) (τ (if 3 = n then lb n + 24 else ub n 1 + 22))
      (τ 0) (τ 1) (τ (n + 1)) := by
  obtain ⟨h0, h1, h2⟩ := uG0_f n
  simp only [Gt.tof, h0, h1, h2]; rfl

/-- `[c_0 … c_{g+1} all 1]` on the control inputs. -/
def Av (n : ℕ) (σ : ℕ → ℕ) (g : ℕ) : ℕ := if ∀ i ≤ g + 1, σ (2 * n - 1 + i) = 1 then 1 else 0

theorem Av_succ (n : ℕ) (σ : ℕ → ℕ) (g : ℕ) :
    Av n σ (g + 1) = if σ (2 * n - 1 + (g + 2)) = 1 ∧ Av n σ g = 1 then 1 else 0 := by
  unfold Av
  by_cases hA : ∀ i ≤ g + 1, σ (2 * n - 1 + i) = 1
  · by_cases h2 : σ (2 * n - 1 + (g + 2)) = 1
    · have hB : ∀ i ≤ g + 1 + 1, σ (2 * n - 1 + i) = 1 := by
        intro i hi
        rcases Nat.lt_or_ge i (g + 2) with hi' | hi'
        · exact hA i (by omega)
        · rw [show i = g + 2 by omega]; exact h2
      rw [if_pos hB, if_pos hA, if_pos ⟨h2, rfl⟩]
    · have hB : ¬∀ i ≤ g + 1 + 1, σ (2 * n - 1 + i) = 1 := fun h' => h2 (h' _ le_rfl)
      rw [if_neg hB, if_pos hA, if_neg (fun h => h2 h.1)]
  · have hB : ¬∀ i ≤ g + 1 + 1, σ (2 * n - 1 + i) = 1 := fun h' => hA fun i hi => h' i (by omega)
    rw [if_neg hB, if_neg hA, if_neg (fun h => zero_ne_one h.2)]

theorem Av_zero {n : ℕ} (hn : 1 ≤ n) (σ : ℕ → ℕ) :
    Av n σ 0 = if σ (2 * n - 1) = 1 ∧ σ (2 * n) = 1 then 1 else 0 := by
  unfold Av
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨by simpa using h 0 (by omega), by
      have := h 1 le_rfl; rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this⟩
  · rintro ⟨h0, h1⟩ i hi
    interval_cases i
    · simpa using h0
    · rwa [show 2 * n - 1 + 1 = 2 * n by omega]

/-- The output condition: ancillas `0`, controls kept, target flipped by all controls. -/
def Out (n : ℕ) (σ : ℕ → ℕ) : Prop :=
  (∀ i < n - 2, σ (n + 1 + i) = 0) ∧ (∀ i < n, σ i = σ (2 * n - 1 + i)) ∧
    σ n = if ∀ i < n, σ (2 * n - 1 + i) = 1 then 1 - σ (3 * n - 1) else σ (3 * n - 1)

/-- Compute gate `g`'s first control value. -/
def xv (n : ℕ) (σ : ℕ → ℕ) (g : ℕ) : ℕ := if g = 0 then σ (2 * n - 1) else σ (2 * n + g)

/-- Compute gate `g`'s second control value. -/
def yv (n : ℕ) (σ : ℕ → ℕ) (g : ℕ) : ℕ := if g = 0 then σ (2 * n) else Av n σ (g - 1)

/-- The forced wire values. -/
def Vals (n : ℕ) (σ τ : ℕ → ℕ) : Prop :=
  (∀ i < n - 2, τ (3 * n + i) = 0) ∧
  (∀ g < n - 2, τ (cb n g + 23) = xv n σ g ∧ τ (cb n g + 25) = yv n σ g ∧
    τ (cb n g + 26) = Av n σ g) ∧
  τ (lb n + 24) = Av n σ (n - 3) ∧
  (∀ k, 1 ≤ k → k < n - 2 → τ (ub n k + 22) = Av n σ (k - 1))

/-- Every gate's `tofE` is `1`. -/
def GatesX (n : ℕ) (τ : ℕ → ℕ) : Prop :=
  (∀ g < n - 2, (cG n g).tof τ = 1) ∧ (tG n).tof τ = 1 ∧ ∀ k < n - 2, (uG n k).tof τ = 1

theorem gates_iff (n : ℕ) (τ : ℕ → ℕ) : (∀ G ∈ gl n, G.tof τ = 1) ↔ GatesX n τ := by
  constructor
  · intro h
    exact ⟨fun g hg => h _ (cG_mem hg), h _ (mem_gl.2 (Or.inr (Or.inl rfl))),
      fun k hk => h _ (uG_mem hk)⟩
  · rintro ⟨h1, h2, h3⟩ G hG
    rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact h1 g hg
    · exact h2
    · exact h3 k hk

theorem Av_step {n : ℕ} (hn : 1 ≤ n) (σ : ℕ → ℕ) (g : ℕ) :
    Av n σ g = if xv n σ g = 1 ∧ yv n σ g = 1 then 1 else 0 := by
  cases g with
  | zero => simp only [xv, yv]; exact Av_zero hn σ
  | succ j =>
    simp only [xv, yv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Av_succ, show 2 * n - 1 + (j + 2) = 2 * n + (j + 1) by omega]

theorem ite_flip (P : Prop) [Decidable P] :
    (if P then 1 - (if P then 1 else 0) else (if P then 1 else 0) : ℕ) = 0 := by
  split_ifs <;> rfl

theorem all_ctl {n : ℕ} (hn : 3 ≤ n) (σ : ℕ → ℕ) :
    (∀ i < n, σ (2 * n - 1 + i) = 1) ↔ (σ (3 * n - 2) = 1 ∧ Av n σ (n - 3) = 1) := by
  unfold Av
  constructor
  · intro h
    refine ⟨by have := h (n - 1) (by omega); rwa [show 2 * n - 1 + (n - 1) = 3 * n - 2 by omega] at this,
      by rw [if_pos fun i hi => h i (by omega)]⟩
  · rintro ⟨h1, h2⟩ i hi
    split_ifs at h2 with h3
    · rcases Nat.lt_or_ge i (n - 1) with hi' | hi'
      · exact h3 i (by omega)
      · rw [show 2 * n - 1 + i = 3 * n - 2 by omega]; exact h1

theorem cG_eqs {n g : ℕ} (hn : 3 ≤ n) (hg : g < n - 2) (σ τ : ℕ → ℕ)
    (hb : ∀ l < 3 * n, τ l = σ l) (h : (cG n g).tof τ = 1) :
    τ (cb n g + 23) = xv n σ g ∧
    τ (cb n g + 25) = (if g = 0 then σ (2 * n) else τ (cb n (g - 1) + 26)) ∧
    τ (cb n g + 26) = if xv n σ g = 1 ∧ τ (cb n g + 25) = 1 then 1 - τ (3 * n + g)
      else τ (3 * n + g) := by
  rw [cG_tof, tofE_one] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : τ (if g = 0 then 2 * n - 1 else 2 * n + g) = xv n σ g := by
    unfold xv; split_ifs <;> exact hb _ (by omega)
  have e1 : τ (if g = 0 then 2 * n else cb n (g - 1) + 26) =
      (if g = 0 then σ (2 * n) else τ (cb n (g - 1) + 26)) := by
    split_ifs
    · exact hb _ (by omega)
    · rfl
  rw [e0] at h1 h3
  rw [e1] at h2 h3
  refine ⟨h1, h2, ?_⟩
  rw [h3, h2]

theorem cG_of {n g : ℕ} (hn : 3 ≤ n) (hg : g < n - 2) (σ τ : ℕ → ℕ)
    (hb : ∀ l < 3 * n, τ l = σ l)
    (h1 : τ (cb n g + 23) = xv n σ g)
    (h2 : τ (cb n g + 25) = (if g = 0 then σ (2 * n) else τ (cb n (g - 1) + 26)))
    (h3 : τ (cb n g + 26) = if xv n σ g = 1 ∧ τ (cb n g + 25) = 1 then 1 - τ (3 * n + g)
      else τ (3 * n + g)) : (cG n g).tof τ = 1 := by
  rw [cG_tof, tofE_one]
  have e0 : τ (if g = 0 then 2 * n - 1 else 2 * n + g) = xv n σ g := by
    unfold xv; split_ifs <;> exact hb _ (by omega)
  have e1 : τ (if g = 0 then 2 * n else cb n (g - 1) + 26) =
      (if g = 0 then σ (2 * n) else τ (cb n (g - 1) + 26)) := by
    split_ifs
    · exact hb _ (by omega)
    · rfl
  rw [e0, e1, ← h2]
  exact ⟨h1, rfl, h3⟩

/-- Gates and clean inits give the forced wire values. -/
theorem vals_of {n : ℕ} (hn : 3 ≤ n) (σ τ : ℕ → ℕ) (hb : ∀ l < 3 * n, τ l = σ l)
    (hG : GatesX n τ) (hI : ∀ i < n - 2, τ (3 * n + i) = 0) : Vals n σ τ := by
  obtain ⟨hC, hT, hU⟩ := hG
  have hz : ∀ g < n - 2, τ (cb n g + 25) = yv n σ g ∧ τ (cb n g + 26) = Av n σ g := by
    intro g
    induction g with
    | zero =>
      intro hg
      obtain ⟨_, h2, h3⟩ := cG_eqs hn hg σ τ hb (hC 0 hg)
      simp only at h2
      have hy : τ (cb n 0 + 25) = yv n σ 0 := by rw [h2]; simp [yv]
      refine ⟨hy, ?_⟩
      rw [h3, hy, hI 0 hg, Av_step (by omega)]
    | succ j ih =>
      intro hg
      obtain ⟨_, h2, h3⟩ := cG_eqs hn hg σ τ hb (hC (j + 1) hg)
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h2
      have hy : τ (cb n (j + 1) + 25) = yv n σ (j + 1) := by
        rw [h2, (ih (by omega)).2]; simp [yv]
      refine ⟨hy, ?_⟩
      rw [h3, hy, hI _ hg, Av_step (by omega)]
  refine ⟨hI, fun g hg => ⟨(cG_eqs hn hg σ τ hb (hC g hg)).1, (hz g hg).1, (hz g hg).2⟩, ?_, ?_⟩
  · rw [tG_tof, tofE_one] at hT
    rw [hT.2.1, (hz _ (by omega)).2]
  · intro k hk1 hk
    have := hU k hk
    rw [uG_tof n k (by omega), tofE_one] at this
    rw [this.2.1, (hz k hk).1]
    simp [yv, show k ≠ 0 by omega]

/-- Uncompute gate `k`'s first output label. -/
def o0 (k : ℕ) : ℕ := if k = 0 then 0 else k + 1

/-- Uncompute gate `k`'s second output label. -/
def o1 (n k : ℕ) : ℕ := if k = 0 then 1 else ub n k + 22

theorem uG_tof' (n k : ℕ) (τ : ℕ → ℕ) : (uG n k).tof τ =
    tofE (τ (cb n k + 23)) (τ (cb n k + 25)) (τ (if k + 3 = n then lb n + 24 else ub n (k + 1) + 22))
      (τ (o0 k)) (τ (o1 n k)) (τ (n + 1 + k)) := by
  by_cases hk : k = 0
  · subst hk; rw [uG0_tof]; rfl
  · rw [uG_tof n k hk]; simp only [o0, o1, hk, if_false]

theorem vals_y {n : ℕ} {σ τ : ℕ → ℕ} (hV : Vals n σ τ) {g : ℕ} (hg : g < n - 2) :
    τ (cb n g + 25) = yv n σ g := by
  exact (hV.2.1 g hg).2.1

theorem vals_in2 {n : ℕ} (hn : 3 ≤ n) {σ τ : ℕ → ℕ} (hV : Vals n σ τ) {k : ℕ} (hk : k < n - 2) :
    τ (if k + 3 = n then lb n + 24 else ub n (k + 1) + 22) = Av n σ k := by
  split_ifs with h
  · rw [hV.2.2.1, show n - 3 = k by omega]
  · rw [hV.2.2.2 (k + 1) (by omega) (by omega), Nat.add_sub_cancel]

/-- Gates and clean inits give the output condition. -/
theorem out_of {n : ℕ} (hn : 3 ≤ n) (σ τ : ℕ → ℕ) (hb : ∀ l < 3 * n, τ l = σ l)
    (hG : GatesX n τ) (hI : ∀ i < n - 2, τ (3 * n + i) = 0) : Out n σ := by
  have hV := vals_of hn σ τ hb hG hI
  obtain ⟨_, hT, hU⟩ := hG
  have hU' : ∀ k < n - 2, τ (o0 k) = xv n σ k ∧ τ (o1 n k) = yv n σ k ∧ τ (n + 1 + k) = 0 := by
    intro k hk
    have := hU k hk
    rw [uG_tof', tofE_one, (hV.2.1 k hk).1, vals_y hV hk, vals_in2 hn hV hk,
      Av_step (by omega)] at this
    exact ⟨this.1, this.2.1, by rw [this.2.2, ite_flip]⟩
  rw [tG_tof, tofE_one, hb (3 * n - 2) (by omega), hb (3 * n - 1) (by omega),
    hb (n - 1) (by omega), hb n (by omega), (hV.2.1 (n - 3) (by omega)).2.2] at hT
  refine ⟨fun i hi => by rw [← hb _ (by omega)]; exact (hU' i hi).2.2, fun i hi => ?_, ?_⟩
  · rw [← hb i (by omega)]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · have := (hU' 0 (by omega)).1; simp only [o0, xv, ↓reduceIte] at this; rw [this]; rfl
      · have := (hU' 0 (by omega)).2.1; simp only [o1, yv, ↓reduceIte] at this; rw [this]
        congr 1; omega
    · rcases Nat.lt_or_ge i (n - 1) with h3 | h3
      · have := (hU' (i - 1) (by omega)).1
        simp only [o0, xv, show i - 1 ≠ 0 by omega, if_false, Nat.sub_add_cancel (by omega : 1 ≤ i)]
          at this
        rw [this]; congr 1; omega
      · rw [show i = n - 1 by omega, hb _ (by omega), hT.1, show 2 * n - 1 + (n - 1) = 3 * n - 2 by omega]
  · rw [hT.2.2]
    by_cases hA : ∀ i < n, σ (2 * n - 1 + i) = 1
    · rw [if_pos hA, if_pos ((all_ctl hn σ).1 hA)]
    · rw [if_neg hA, if_neg (fun h => hA ((all_ctl hn σ).2 h))]

/-- The forced wire values and the output condition give every gate. -/
theorem gates_of {n : ℕ} (hn : 3 ≤ n) (σ τ : ℕ → ℕ) (hb : ∀ l < 3 * n, τ l = σ l)
    (hV : Vals n σ τ) (hO : Out n σ) : GatesX n τ := by
  obtain ⟨hI, hC, hT, hW⟩ := hV
  have hV : Vals n σ τ := ⟨hI, hC, hT, hW⟩
  obtain ⟨hOa, hOc, hOt⟩ := hO
  refine ⟨fun g hg => ?_, ?_, fun k hk => ?_⟩
  · refine cG_of hn hg σ τ hb (hC g hg).1 ?_ ?_
    · rw [(hC g hg).2.1]; unfold yv
      split_ifs with h0
      · rfl
      · rw [(hC (g - 1) (by omega)).2.2]
    · rw [(hC g hg).2.2, vals_y hV hg, hI g hg, Av_step (by omega)]
  · rw [tG_tof, tofE_one, hb (3 * n - 2) (by omega), hb (3 * n - 1) (by omega),
      hb (n - 1) (by omega), hb n (by omega), (hC (n - 3) (by omega)).2.2, hT]
    refine ⟨?_, rfl, ?_⟩
    · rw [hOc (n - 1) (by omega), show 2 * n - 1 + (n - 1) = 3 * n - 2 by omega]
    · rw [hOt]
      by_cases hA : ∀ i < n, σ (2 * n - 1 + i) = 1
      · rw [if_pos hA, if_pos ((all_ctl hn σ).1 hA)]
      · rw [if_neg hA, if_neg (fun h => hA ((all_ctl hn σ).2 h))]
  · rw [uG_tof', tofE_one, (hC k hk).1, vals_y hV hk, vals_in2 hn hV hk, Av_step (by omega),
      hb (n + 1 + k) (by omega), hOa k hk, ite_flip]
    refine ⟨?_, ?_, rfl⟩
    · by_cases h0 : k = 0
      · subst h0; simp only [o0, xv, ↓reduceIte]; rw [hb 0 (by omega), hOc 0 (by omega)]; rfl
      · simp only [o0, xv, h0, if_false]
        rw [hb _ (by omega), hOc (k + 1) (by omega)]; congr 1; omega
    · by_cases h0 : k = 0
      · subst h0; simp only [o1, yv, ↓reduceIte]; rw [hb 1 (by omega), hOc 1 (by omega)]
        congr 1; omega
      · simp only [o1, h0, if_false]
        rw [hW k (by omega) hk]; simp [yv, h0]

theorem core {n : ℕ} (hn : 3 ≤ n) (σ τ : ℕ → ℕ) (hb : ∀ l < 3 * n, τ l = σ l) :
    (GatesX n τ ∧ ∀ i < n - 2, τ (3 * n + i) = 0) ↔ (Vals n σ τ ∧ Out n σ) :=
  ⟨fun h => ⟨vals_of hn σ τ hb h.1 h.2, out_of hn σ τ hb h.1 h.2⟩,
    fun h => ⟨gates_of hn σ τ hb h.1 h.2, h.1.1⟩⟩

/-! ## Pinning the wires -/

theorem memW {n : ℕ} {l : ℕ} (h : l ∈ W n) :
    (∃ i < n - 2, l = 3 * n + i) ∨
    (∃ g < n - 2, l = cb n g + 23 ∨ l = cb n g + 25 ∨ l = cb n g + 26) ∨
    l = lb n + 24 ∨ (∃ k, 1 ≤ k ∧ k < n - 2 ∧ l = ub n k + 22) := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_range'_1] at h
    exact Or.inl ⟨l - 3 * n, by omega, by omega⟩
  · obtain ⟨G, hG, hx⟩ := List.mem_flatMap.1 h
    rcases mem_gl.1 hG with ⟨g, hg, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · rw [cG_wires] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (Or.inl ⟨g, hg, hx⟩)
    · rw [tG_wires] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (Or.inr (Or.inl hx))
    · by_cases h0 : k = 0
      · subst h0; rw [uG0_wires] at hx; simp at hx
      · rw [uG_wires n k h0] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact Or.inr (Or.inr (Or.inr ⟨k, by omega, hk, hx⟩))

theorem W_ge {n : ℕ} (hn : 3 ≤ n) {l : ℕ} (h : l ∈ W n) : 3 * n ≤ l ∧ l < rb n := by
  rcases memW h with ⟨i, hi, rfl⟩ | ⟨g, hg, h | h | h⟩ | h | ⟨k, hk1, hk, h⟩ <;>
    (try subst h) <;> simp only [rb, ub, lb, cb] <;> omega

theorem W_nodup {n : ℕ} (hn : 3 ≤ n) : (W n).Nodup :=
  ((int_perm hn).nodup_iff.1 (by show (range' _ _).Nodup; exact List.nodup_range')).sublist
    (List.sublist_append_left _ _)

/-- The forced value of wire label `l`. -/
def vW (n : ℕ) (σ : ℕ → ℕ) (l : ℕ) : ℕ :=
  if l < cb n 0 then 0
  else if l < lb n then
    (if (l - cb n 0) % 27 = 23 then xv n σ ((l - cb n 0) / 27)
     else if (l - cb n 0) % 27 = 25 then yv n σ ((l - cb n 0) / 27) else Av n σ ((l - cb n 0) / 27))
  else if l < ub n (n - 3) then Av n σ (n - 3)
  else Av n σ (n - 3 - (l - ub n (n - 3)) / 25 - 1)

theorem vW_init {n i : ℕ} (hi : i < n - 2) (σ : ℕ → ℕ) : vW n σ (3 * n + i) = 0 := by
  rw [vW, if_pos (by simp only [cb]; omega)]

theorem vW_c {n g : ℕ} (hg : g < n - 2) (σ : ℕ → ℕ) :
    vW n σ (cb n g + 23) = xv n σ g ∧ vW n σ (cb n g + 25) = yv n σ g ∧
      vW n σ (cb n g + 26) = Av n σ g := by
  have a1 : ∀ j < 27, (cb n g + j - cb n 0) % 27 = j := fun j hj => by simp only [cb]; omega
  have a2 : ∀ j < 27, (cb n g + j - cb n 0) / 27 = g := fun j hj => by simp only [cb]; omega
  have b1 : ∀ j < 27, ¬ cb n g + j < cb n 0 := fun j _ => by simp only [cb]; omega
  have b2 : ∀ j < 27, cb n g + j < lb n := fun j _ => by simp only [lb, cb]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [vW, if_neg (b1 23 (by omega)), if_pos (b2 23 (by omega)), a1 23 (by omega), if_pos rfl,
      a2 23 (by omega)]
  · rw [vW, if_neg (b1 25 (by omega)), if_pos (b2 25 (by omega)), a1 25 (by omega),
      if_neg (by omega), if_pos rfl, a2 25 (by omega)]
  · rw [vW, if_neg (b1 26 (by omega)), if_pos (b2 26 (by omega)), a1 26 (by omega),
      if_neg (by omega), if_neg (by omega), a2 26 (by omega)]

theorem vW_t {n : ℕ} (σ : ℕ → ℕ) : vW n σ (lb n + 24) = Av n σ (n - 3) := by
  rw [vW, if_neg (by simp only [lb, cb]; omega), if_neg (by omega),
    if_pos (by simp only [ub]; omega)]

theorem vW_u {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : k < n - 2) (σ : ℕ → ℕ) :
    vW n σ (ub n k + 22) = Av n σ (k - 1) := by
  rw [vW, if_neg (by simp only [ub, lb, cb]; omega), if_neg (by simp only [ub, lb, cb]; omega),
    if_neg (by simp only [ub]; omega)]
  congr 1
  have : (ub n k + 22 - ub n (n - 3)) / 25 = n - 3 - k := by simp only [ub]; omega
  rw [this]; omega

theorem pin_iff {n : ℕ} (hn : 3 ≤ n) (σ τ : ℕ → ℕ) :
    (∀ l ∈ W n, τ l = vW n σ l) ↔ Vals n σ τ := by
  constructor
  · intro h
    refine ⟨fun i hi => (h _ (init_W hi)).trans (vW_init hi σ), fun g hg => ?_, ?_, ?_⟩
    · have hw : ∀ j, j = 23 ∨ j = 25 ∨ j = 26 → cb n g + j ∈ W n := fun j hj =>
        mem_W_wire (cG_mem hg) (by rw [cG_wires]; rcases hj with rfl | rfl | rfl <;> simp)
      obtain ⟨e1, e2, e3⟩ := vW_c hg σ
      exact ⟨(h _ (hw 23 (by omega))).trans e1, (h _ (hw 25 (by omega))).trans e2,
        (h _ (hw 26 (by omega))).trans e3⟩
    · exact (h _ (mem_W_wire (mem_gl.2 (Or.inr (Or.inl rfl))) (by rw [tG_wires]; simp))).trans
        (vW_t σ)
    · intro k hk1 hk
      exact (h _ (mem_W_wire (uG_mem hk) (by rw [uG_wires n k (by omega)]; simp))).trans
        (vW_u hn hk1 hk σ)
  · rintro ⟨hI, hC, hT, hU⟩ l hl
    rcases memW hl with ⟨i, hi, rfl⟩ | ⟨g, hg, rfl | rfl | rfl⟩ | rfl | ⟨k, hk1, hk, rfl⟩
    · rw [hI i hi, vW_init hi]
    · rw [(hC g hg).1, (vW_c hg σ).1]
    · rw [(hC g hg).2.1, (vW_c hg σ).2.1]
    · rw [(hC g hg).2.2, (vW_c hg σ).2.2]
    · rw [hT, vW_t σ]
    · rw [hU k hk1 hk, vW_u hn hk1 hk σ]

theorem Av_lt (n : ℕ) (σ : ℕ → ℕ) (g : ℕ) : Av n σ g < 2 := by
  unfold Av; split_ifs <;> omega

theorem vW_lt {n : ℕ} (hn : 3 ≤ n) (σ : ℕ → ℕ) (hσ : ∀ l < 3 * n, σ l < 2) {l : ℕ}
    (hl : l ∈ W n) : vW n σ l < 2 := by
  have hx : ∀ g < n - 2, xv n σ g < 2 := fun g hg => by unfold xv; split_ifs <;> exact hσ _ (by omega)
  have hy : ∀ g < n - 2, yv n σ g < 2 := fun g hg => by
    unfold yv; split_ifs
    · exact hσ _ (by omega)
    · exact Av_lt _ _ _
  rcases memW hl with ⟨i, hi, rfl⟩ | ⟨g, hg, rfl | rfl | rfl⟩ | rfl | ⟨k, hk1, hk, rfl⟩
  · rw [vW_init hi]; omega
  · rw [(vW_c hg σ).1]; exact hx g hg
  · rw [(vW_c hg σ).2.1]; exact hy g hg
  · rw [(vW_c hg σ).2.2]; exact Av_lt _ _ _
  · rw [vW_t σ]; exact Av_lt _ _ _
  · rw [vW_u hn hk1 hk σ]; exact Av_lt _ _ _

/-! ## The two entries -/

theorem prod_ite {β : Type*} (l : List β) (p : β → Prop) [DecidablePred p] (a : ℂ) :
    (l.map fun b => if p b then a else 0).prod = if ∀ b ∈ l, p b then a ^ l.length else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp,
      List.length_cons, pow_succ]
    by_cases hb : p b <;> by_cases hl : ∀ x ∈ l, p x <;> simp [hb, hl, mul_comm]

/-- The `Init` nodes' entry. -/
theorem initN_val (E : Env) (h0 : E.dimv 0 = 2) (hp : E.phase 0 = fun _ => 0) (n o : ℕ)
    (τ : ℕ → ℕ) (hτ : ∀ i < n - 2, τ (o + i) < 2) :
    prodVal E (initN n o) τ =
      if ∀ i < n - 2, τ (o + i) = 0 then ((Real.sqrt 2 : ℝ) : ℂ) ^ (n - 2) else 0 := by
  unfold prodVal initN
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left (g := fun i => if τ (o + i) = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else 0)
    fun i hi => init_val E h0 hp τ _ (hτ i (List.mem_range.1 hi)), prod_ite, List.length_range]
  simp only [List.mem_range]

theorem f_W {n : ℕ} (hn : 3 ≤ n) {G : Gt} (hG : G ∈ gl n) {i : ℕ} (hi : i < 6) :
    G.f i ∈ W n ∨ G.f i < 3 * n := by
  have hT : ∀ x ∈ labelsOf G.T, x < 30 := by
    rcases mem_gl.1 hG with ⟨g, _, rfl⟩ | rfl | ⟨k, _, rfl⟩
    · exact labs_lt
    · exact labs_lt
    · exact labsR_lt
  have hiT : i ∈ labelsOf G.T := by
    rcases mem_gl.1 hG with ⟨g, _, rfl⟩ | rfl | ⟨k, _, rfl⟩ <;>
      (simp only [cG, tG, uG]; interval_cases i <;> decide)
  have hok : GOk G.T G.fin G.out G.i0 G.i1 G.i2 G.base := by
    rcases mem_gl.1 hG with ⟨g, _, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact cG_ok hn
    · exact tG_ok hn
    · exact uG_ok hn hk
  have hmem : G.f i ∈ labelsOf G.nodes := by
    unfold Gt.nodes
    rw [gate_eq _ _ _ _ _ _ _ hT]
    obtain ⟨nd, hnd, hx⟩ := List.mem_flatMap.1 hiT
    refine List.mem_flatMap.2 ⟨nd.rename G.f, List.mem_map_of_mem hnd, ?_⟩
    simp only [Node.labels, Node.rename, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl ⟨i, hx, rfl⟩
    · exact Or.inr ⟨i, hx, rfl⟩
  have hnot : G.f i ∉ G.int := by
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.1 h
    have := gext_inj hok he
    subst this
    rcases mem_gl.1 hG with ⟨g, _, rfl⟩ | rfl | ⟨k, _, rfl⟩ <;>
      (simp only [cG, tG, uG] at hy; interval_cases y <;> revert hy <;> decide)
  rcases lab_W hn hG hmem with h | h | h
  · exact absurd h hnot
  · exact Or.inl h
  · exact Or.inr h

open Classical in
/-- The V-chain's entry. -/
theorem engL_val {n : ℕ} (hn : 3 ≤ n) (E : Env) (hE : EOk E n) (σ : ℕ → ℕ)
    (hσ : ∀ l < 3 * n, σ l < 2) :
    eval E (engL n) σ = ((Real.sqrt 2 : ℝ) : ℂ) ^ (n - 2) * (1 / 8) ^ (2 * n - 3) *
      (if Out n σ then 1 else 0) := by
  have h0 : E.dimv 0 = 2 := by rw [hE.hdim 0 (by omega)]; rfl
  have hp : E.phase 0 = fun _ => 0 := by rw [hE.hph 0 (by omega)]; rfl
  set K := ((Real.sqrt 2 : ℝ) : ℂ) ^ (n - 2) * (1 / 8) ^ (2 * n - 3) * (if Out n σ then 1 else 0)
  rw [engL_sum hn]
  rw [sumOver_congr _ _ _ (fun τ => if ∀ l ∈ W n, τ l = vW n σ l then K else 0) σ ?_]
  · exact sumOver_pinV (W n) (W_nodup hn) (vW n σ)
      (fun w hw => by rw [hE.hL w (W_ge hn hw).2]; exact vW_lt hn σ hσ hw) (fun _ => K) σ
  intro τ hoff hin
  have hb : ∀ l < 3 * n, τ l = σ l := fun l hl => hoff l fun h => by
    have := (W_ge hn h).1; omega
  have h2 : ∀ l, l ∈ W n ∨ l < 3 * n → τ l < 2 := by
    rintro l (h | h)
    · have := hin l h; rwa [hE.hL l (W_ge hn h).2] at this
    · rw [hb l h]; exact hσ l h
  have hgate : ∀ G ∈ gl n, sumOver (labDim E) G.int (prodVal E G.nodes) τ =
      if G.tof τ = 1 then 1 / 8 else 0 := by
    intro G hG
    have := gt_val E hn hE hG τ fun i hi => h2 _ (f_W hn hG hi)
    rw [tof_01] at this
    split_ifs at this ⊢ <;> linear_combination this / 8
  rw [List.map_congr_left hgate, prod_ite,
    initN_val E h0 hp n (3 * n) τ fun i hi => h2 _ (Or.inl (init_W hi))]
  have hlen : (gl n).length = 2 * n - 3 := by simp [gl]; omega
  rw [hlen]
  have hc := (gates_iff n τ).trans (Iff.rfl)
  by_cases hP : ∀ l ∈ W n, τ l = vW n σ l
  · rw [if_pos hP]
    have hV := (pin_iff hn σ τ).1 hP
    by_cases hO : Out n σ
    · obtain ⟨hG, hI⟩ := (core hn σ τ hb).2 ⟨hV, hO⟩
      rw [if_pos hI, if_pos (hc.2 hG)]
      simp only [K, if_pos hO]; ring
    · have : ¬ ((∀ G ∈ gl n, G.tof τ = 1) ∧ ∀ i < n - 2, τ (3 * n + i) = 0) := fun h =>
        hO ((core hn σ τ hb).1 ⟨hc.1 h.1, h.2⟩).2
      simp only [K, if_neg hO, mul_zero]
      by_cases hI : ∀ i < n - 2, τ (3 * n + i) = 0
      · rw [if_neg fun h => this ⟨h, hI⟩, mul_zero]
      · rw [if_neg hI, zero_mul]
  · rw [if_neg hP]
    by_cases hI : ∀ i < n - 2, τ (3 * n + i) = 0
    · by_cases hG : ∀ G ∈ gl n, G.tof τ = 1
      · exact absurd ((pin_iff hn σ τ).2 ((core hn σ τ hb).1 ⟨hc.1 hG, hI⟩).1) hP
      · rw [if_neg hG, mul_zero]
    · rw [if_neg hI, zero_mul]

theorem mcxNodes_congr {k b : ℕ} {ci ci' co co' : ℕ → ℕ} (ti tt : ℕ)
    (hci : ∀ i < k, ci i = ci' i) (hco : ∀ i < k, co i = co' i) :
    mcxNodes k b ci co ti tt = mcxNodes k b ci' co' ti tt := by
  have hb : (range k).map (bNode k b ci) = (range k).map (bNode k b ci') :=
    List.map_congr_left fun j hj => by
      have hj' := List.mem_range.1 hj
      unfold bNode
      rw [hci 0 (by omega)]
      by_cases h1 : j + 1 < k
      · simp only [h1, ↓reduceIte, hci (j + 1) h1]
      · simp only [h1, ↓reduceIte]
  have hs : (range k).reverse.map (sNode k b co) = (range k).reverse.map (sNode k b co') :=
    List.map_congr_left fun j hj => by
      have hj' := List.mem_range.1 (List.mem_reverse.1 hj)
      unfold sNode
      rw [hco 0 (by omega)]
      by_cases h1 : j + 1 = k
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte, hco (j + 1) (by omega)]
  unfold mcxNodes
  rw [hb, hs]

open Classical in
/-- The spec's entry. -/
theorem engR_val {n : ℕ} (hn : 3 ≤ n) (E : Env) (hE : EOk E n) (σ : ℕ → ℕ)
    (hσ : ∀ l < 3 * n, σ l < 2) :
    eval E (engR n) σ = ((Real.sqrt 2 : ℝ) : ℂ) ^ (n - 2) * (if Out n σ then 1 else 0) := by
  have h0 : E.dimv 0 = 2 := by rw [hE.hdim 0 (by omega)]; rfl
  have hp : E.phase 0 = fun _ => 0 := by rw [hE.hph 0 (by omega)]; rfl
  set ci' : ℕ → ℕ := fun i => if i < n then 2 * n - 1 + i else 0
  set co' : ℕ → ℕ := fun i => if i < n then i else 0
  have hm : mcxNodes n (rb n) (fun i => 2 * n - 1 + i) id (3 * n - 1) n =
      mcxNodes n (rb n) ci' co' (3 * n - 1) n :=
    mcxNodes_congr _ _ (fun i hi => by simp [ci', hi]) (fun i hi => by simp [co', hi])
  have hrb : 3 * n ≤ rb n := by simp only [rb, ub, lb, cb]; omega
  unfold eval engR
  simp only
  rw [show prodVal E (initN n (n + 1) ++ mcxNodes n (rb n) (fun i => 2 * n - 1 + i) id (3 * n - 1) n)
      = fun τ => prodVal E (initN n (n + 1)) τ * prodVal E (mcxNodes n (rb n) ci' co' (3 * n - 1) n) τ
      from funext fun τ => by rw [prodVal_append, hm]]
  rw [sumOver_const_mul _ _ (labelsOf (initN n (n + 1))) _ _ (prodVal_reads E _) (fun x hx => by
    simp only [labelsOf, initN, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
    simp only [Node.labels, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
    subst hx; simp only [List.mem_range'_1]; omega)]
  have hmcx := mcx_den E (k := n) (b := rb n) ci' co' (3 * n - 1) n (by omega) hE.hdim hE.hφ hE.hD
    hE.hD2 (fun i => by simp only [ci']; split_ifs <;> omega)
    (fun i => by simp only [co']; split_ifs <;> omega) (by omega) (by omega) σ
    (fun i hi => by simp only [ci', if_pos hi]; exact hσ _ (by omega)) (hσ _ (by omega)) (hσ _ (by omega))
  unfold eval mcxNet at hmcx
  rw [hmcx, initN_val E h0 hp n (n + 1) σ fun i hi => hσ _ (by omega)]
  have e1 : (∀ i < n, σ (co' i) = σ (ci' i)) ↔ ∀ i < n, σ i = σ (2 * n - 1 + i) :=
    forall₂_congr fun i hi => by simp only [ci', co', if_pos hi]
  have e2 : (∀ i < n, σ (ci' i) = 1) ↔ ∀ i < n, σ (2 * n - 1 + i) = 1 :=
    forall₂_congr fun i hi => by simp only [ci', if_pos hi]
  have e3 : ((∀ i < n, σ (co' i) = σ (ci' i)) ∧
      σ n = if ∀ i < n, σ (ci' i) = 1 then 1 - σ (3 * n - 1) else σ (3 * n - 1)) ↔
      ((∀ i < n, σ i = σ (2 * n - 1 + i)) ∧
      σ n = if ∀ i < n, σ (2 * n - 1 + i) = 1 then 1 - σ (3 * n - 1) else σ (3 * n - 1)) := by
    rw [e1]
    constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;> rw [b] <;> simp only [e2]
  simp only [e3]
  unfold Out
  by_cases hA : ∀ i < n - 2, σ (n + 1 + i) = 0
  · by_cases hB : (∀ i < n, σ i = σ (2 * n - 1 + i)) ∧
        σ n = if ∀ i < n, σ (2 * n - 1 + i) = 1 then 1 - σ (3 * n - 1) else σ (3 * n - 1)
    · rw [if_pos hA, if_pos hB, if_pos ⟨hA, hB⟩]
    · rw [if_pos hA, if_neg hB, if_neg fun h => hB h.2]
  · rw [if_neg hA, zero_mul, if_neg fun h => hA h.1, mul_zero]

open Classical in
/-- The mct V-chain equals its spec for every `n ≥ 3`. -/
theorem mct_every {n : ℕ} (hn : 3 ≤ n) (E : Env) (hE : EOk E n) :
    Equal E (8 ^ (2 * n - 3)) (engL n) 1 (engR n) := by
  refine ⟨List.Perm.refl _, fun σ hσ => ?_⟩
  have hσ' : ∀ l < 3 * n, σ l < 2 := fun l hl => by
    have := hσ l (List.mem_range.2 hl)
    rwa [hE.hL l (by simp only [rb, ub, lb, cb]; omega)] at this
  rw [engL_val hn E hE σ hσ', engR_val hn E hE σ hσ', one_mul, ← mul_assoc, ← mul_assoc,
    mul_comm ((8 : ℂ) ^ (2 * n - 3)), mul_assoc _ ((8 : ℂ) ^ (2 * n - 3)), ← mul_pow]
  norm_num


/-- `mct_every` at the scalars `s₁ = s₂ · 8 ^ (2n - 3)`. -/
theorem mct_scaled {n : ℕ} (hn : 3 ≤ n) (E : Env) (hE : EOk E n) (s₁ s₂ : ℂ)
    (h : s₁ = s₂ * 8 ^ (2 * n - 3)) : Equal E s₁ (engL n) s₂ (engR n) :=
  ⟨List.Perm.refl _, fun σ hσ => by
    rw [h, mul_assoc, (mct_every hn E hE).2 σ hσ, one_mul]⟩

end McxEvery

end ArchytasZX
