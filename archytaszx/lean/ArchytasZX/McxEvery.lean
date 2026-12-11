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

end McxEvery

end ArchytasZX
