/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamK

/-!
# The expansion in a given key order

`expandKs D sg ks`: the expansion with its boundary listed in the key order of the key data `sg`
in place of `D.keySig` (`expandKs_keySig`: at `D.keySig` it is `expandK`).
`DEqual_expandKs_of_checks`: equal family networks of two checked boxed diagrams with the same
boundary data are equal expansions in the key order of any one key data, at every multiplicity.
-/

namespace ArchytasZX

namespace Diagram

variable (D : Diagram)

/-- Every slot copy, in the key order of `sg`. -/
def SLs (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) : List (ℕ × List ℕ) :=
  (D.SDom ks).insertionSort fun x y =>
    lexLe (keyOf (sg.getD x.1 ([], [])) x.1 x.2) (keyOf (sg.getD y.1 ([], [])) y.1 y.2)

/-- The expansion with its boundary in the key order of `sg`. -/
def expandKs (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) : Diagram :=
  let E := D.expand ks
  let L := (D.SLs sg ks).map fun x => E.bnd.getD (D.bidx ks x).1 Port.dflt
  { E with outs := L.take E.outs.length, ins := L.drop E.outs.length }

/-- The slots of the expansion read in the key order of `sg`. -/
def readKs (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) (σ'' : ℕ → ℕ) (i : ℕ) (t : List ℕ) : ℕ :=
  σ'' ((D.SLs sg ks).idxOf (i, t))

theorem expandKs_keySig (ks : ℕ → ℕ) : D.expandKs D.keySig ks = D.expandK ks := rfl

variable {D}

theorem SLs_perm (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) : (D.SLs sg ks).Perm (D.SDom ks) :=
  List.perm_insertionSort _ _

section ord

variable (hW : WF D) (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ)

include hW in
theorem Ls_perm : ((D.SLs sg ks).map fun x => (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt).Perm
    (D.expand ks).bnd := by
  obtain ⟨-, hWe, hbe⟩ := evalD_expand D ks ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩
    hW (fun _ _ => 0)
  have hb := bidx_bij (ks := ks) hW
  have h1 : ((D.SDom ks).map (D.bidx ks)).Perm ((D.expand ks).SDom ks) := by
    refine (List.perm_ext_iff_of_nodup ((SDom_nodup ks).map_on fun x hx y hy e => hb.inj x hx y hy e)
      (SDom_nodup ks)).2 fun y => ?_
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hb.mem x hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hb.onto y hy
      exact List.mem_map.2 ⟨x, hx, rfl⟩
  have h2 := (SLs_perm (D := D) sg ks).map
    (fun x => (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt)
  refine h2.trans ?_
  have h3 := h1.map (fun y => (D.expand ks).bnd.getD y.1 Port.dflt)
  rw [List.map_map, SDom_boxfree hbe, List.map_map] at h3
  simp only [Function.comp_def] at h3
  rw [range_getD] at h3
  exact h3

include hW in
theorem Ls_inj : ∀ x ∈ D.SLs sg ks, ∀ y ∈ D.SLs sg ks,
    (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt = (D.expand ks).bnd.getD (D.bidx ks y).1 Port.dflt →
      x = y := by
  obtain ⟨-, hWe, -⟩ := evalD_expand D ks ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩
    hW (fun _ _ => 0)
  intro x hx y hy e
  have hx' := (SLs_perm sg ks).mem_iff.1 hx
  have hy' := (SLs_perm sg ks).mem_iff.1 hy
  obtain ⟨x2, hx1⟩ := bidx_slot hW ks x hx'
  obtain ⟨y2, hy1⟩ := bidx_slot hW ks y hy'
  rw [List.getD_eq_getElem _ _ hx1, List.getD_eq_getElem _ _ hy1] at e
  have := (List.Nodup.getElem_inj_iff (WF.bnd_nodup hWe)).1 e
  exact (bidx_bij hW).inj x hx' y hy' (Prod.ext this (x2.trans y2.symm))

end ord

/-- The expansion in the key order of `sg` is the digit sum with the slots read in that order. -/
theorem eval_expandKs_evalD (hW : WF D) (sg : List (List ℕ × List ℕ)) (E : Env) (σ'' : ℕ → ℕ)
    (hσ : (D.expandKs sg E.mult).InRange E σ'') :
    (D.expandKs sg E.mult).eval E σ'' = D.evalD E E.mult (D.readKs sg E.mult σ'') := by
  set ks := E.mult
  obtain ⟨-, hWe, -⟩ := evalD_expand D ks ⟨fun _ => 0, fun _ _ => 0, [], fun _ => 0, fun _ _ => 1⟩
    hW (fun _ _ => 0)
  set Ex := D.expand ks
  set h : ℕ × List ℕ → Port := fun x => Ex.bnd.getD (D.bidx ks x).1 Port.dflt
  set L := (D.SLs sg ks).map h
  have hbK : (D.expandKs sg ks).bnd = L := by
    simp only [expandKs, bnd]; exact List.take_append_drop _ _
  have hpL : L.Perm Ex.bnd := Ls_perm hW sg ks
  have hndE := WF.bnd_nodup hWe
  have hdimK : (D.expandKs sg ks).portDim = Ex.portDim := rfl
  rw [eval_perm Ex (D.expandKs sg ks) rfl rfl (hbK ▸ hpL) hndE, hbK]
  rw [eval_expand_evalD hW E _ fun s hs => ?_]
  · refine evalD_slots hW E ks _ _ fun i hi t ht => ?_
    have hx : (i, t) ∈ D.SDom ks := (mem_SDom D ks _).2 ⟨hi, ht⟩
    have hx' : (i, t) ∈ D.SLs sg ks := (SLs_perm sg ks).mem_iff.2 hx
    rw [bmap_read]
    simp only [readKs]
    exact congrArg σ'' (idxOf_map_inj h _ (Ls_inj hW sg ks) _ hx')
  · have hs' : s < Ex.bnd.length := hs
    have hmem : Ex.bnd[s] ∈ L := hpL.mem_iff.2 (List.getElem_mem hs')
    have hr := List.idxOf_lt_length_of_mem hmem
    have := hσ (L.idxOf Ex.bnd[s]) (by rw [hbK]; exact hr)
    simp only [bdims, hbK, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some, List.getElem_idxOf, hdimK]
      at this
    have key : σ'' (L.idxOf (Ex.bnd.getD s Port.dflt)) < E.dimv (Ex.bdims.getD s 0) := by
      simp only [List.getD_eq_getElem _ _ hs', bdims, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hs', Option.map_some, Option.getD_some]
      exact this
    exact key

theorem bdims_expandKs (hW : WF D) (sg : List (List ℕ × List ℕ)) (ks : ℕ → ℕ) :
    (D.expandKs sg ks).bdims = (D.SLs sg ks).map fun x => D.portDim (D.bnd.getD x.1 Port.dflt) := by
  have hbK : (D.expandKs sg ks).bnd =
      (D.SLs sg ks).map fun x => (D.expand ks).bnd.getD (D.bidx ks x).1 Port.dflt := by
    simp only [expandKs, bnd]; exact List.take_append_drop _ _
  have hdimK : (D.expandKs sg ks).portDim = (D.expand ks).portDim := rfl
  rw [bdims, hbK, hdimK, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  exact (bidx_bij hW).dim x ((SLs_perm sg ks).mem_iff.1 hx)

theorem SLs_congr {D₁ D₂ : Diagram} (hbd : D₁.bndData = D₂.bndData) (sg : List (List ℕ × List ℕ))
    (ks : ℕ → ℕ) : D₁.SLs sg ks = D₂.SLs sg ks := by
  unfold SLs
  rw [SDom_congr hbd]

/-- Equal family networks give equal expansions in the key order of `sg` when the boundary data
agree. -/
theorem DEqual_expandKs_of_net {D₁ D₂ : Diagram} (hW₁ : WF D₁) (hW₂ : WF D₂) (E : Env) (o₁ o₂ : ℕ)
    (s₁ s₂ : ℂ) (ho₁ : D₁.bnd.length ≤ o₁) (ho₂ : D₂.bnd.length ≤ o₂)
    (hN₁ : ∀ n ∈ D₁.nodes, D₁.NodeS E n) (hN₂ : ∀ n ∈ D₂.nodes, D₂.NodeS E n)
    (hl₁ : ∀ j (hj : j < D₁.wires.length), labDim E (o₁ + j) =
      E.dimv (D₁.portDim D₁.wires[j].1) ^ size E.mult (D₁.legChain D₁.wires[j].1))
    (hl₂ : ∀ j (hj : j < D₂.wires.length), labDim E (o₂ + j) =
      E.dimv (D₂.portDim D₂.wires[j].1) ^ size E.mult (D₂.legChain D₂.wires[j].1))
    (hb : ∀ i (hi : i < D₁.bnd.length), labDim E i =
      E.dimv (D₁.portDim D₁.bnd[i]) ^ size E.mult (D₁.legChain D₁.bnd[i]))
    (hbd : D₁.bndData = D₂.bndData) (sg : List (List ℕ × List ℕ))
    (hEq : Equal E s₁ (D₁.toNetB o₁) s₂ (D₂.toNetB o₂)) :
    DEqual E s₁ (D₁.expandKs sg E.mult) s₂ (D₂.expandKs sg E.mult) := by
  obtain ⟨hlen, hd⟩ := bndData_at hbd
  have hSL := SLs_congr hbd sg E.mult
  have hexp : (D₁.expandKs sg E.mult).bdims = (D₂.expandKs sg E.mult).bdims := by
    rw [bdims_expandKs hW₁, bdims_expandKs hW₂, hSL]
    refine List.map_congr_left fun x hx => ?_
    have hx' := (SLs_perm sg E.mult).mem_iff.1 (hSL ▸ hx : x ∈ D₁.SLs sg E.mult)
    obtain ⟨hi, -⟩ := (mem_SDom D₁ E.mult x).1 hx'
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi), (hd _ hi (hlen ▸ hi)).1]
  refine ⟨hexp, fun σ'' hσ => ?_⟩
  have hσ₂ : (D₂.expandKs sg E.mult).InRange E σ'' := by
    intro i hi
    have hl : (D₂.expandKs sg E.mult).bnd.length = (D₁.expandKs sg E.mult).bnd.length := by
      simpa [bdims] using (congrArg List.length hexp).symm
    rw [← hexp]; exact hσ i (hl ▸ hi)
  have hρ : D₂.readKs sg E.mult σ'' = D₁.readKs sg E.mult σ'' := by
    funext i t; simp only [readKs, hSL]
  set ρ := D₁.readKs sg E.mult σ''
  rw [eval_expandKs_evalD hW₁ sg E σ'' hσ, eval_expandKs_evalD hW₂ sg E σ'' hσ₂, hρ]
  by_cases hin : ∀ i (hi : i < D₁.bnd.length), ∀ t ∈ cidx E.mult (D₁.legChain D₁.bnd[i]),
      ρ i t < E.dimv (D₁.portDim D₁.bnd[i])
  · have hin₂ : ∀ i (hi : i < D₂.bnd.length), ∀ t ∈ cidx E.mult (D₂.legChain D₂.bnd[i]),
        ρ i t < E.dimv (D₂.portDim D₂.bnd[i]) := fun i hi t ht => by
      have h₁ : i < D₁.bnd.length := hlen ▸ hi
      obtain ⟨e1, e2⟩ := hd i h₁ hi
      rw [← e2] at ht
      rw [← e1]
      exact hin i h₁ t ht
    rw [evalD_net hW₁ E o₁ ho₁ hN₁ hl₁ ρ hin, evalD_net hW₂ E o₂ ho₂ hN₂ hl₂ ρ hin₂,
      ← packB_congr hbd]
    refine hEq.2 _ fun l hl => ?_
    have hi : l < D₁.bnd.length := by simpa [toNetB] using hl
    rw [hb l hi]
    simp only [packB, if_pos hi, List.getD_eq_getElem _ _ hi]
    exact packC_lt _ _ _ _ fun u hu => hin l hi u hu
  · push_neg at hin
    obtain ⟨i, hi, t, ht, hout⟩ := hin
    have hi₂ : i < D₂.bnd.length := hlen ▸ hi
    obtain ⟨e1, e2⟩ := hd i hi hi₂
    rw [evalD_out E E.mult ρ i hi hW₁ t ht hout,
      evalD_out E E.mult ρ i hi₂ hW₂ t (by rw [← e2]; exact ht) (by rw [← e1]; exact hout)]
    simp

/-- Equal family networks of two checked boxed diagrams with the same boundary data are equal
expansions at `ks`, the first in key order and the second in the first's key order. -/
theorem DEqual_expandKs_of_checks {F : Fam} {D₁ D₂ : Diagram} {o₁ o₂ : ℕ} (ks : ℕ → ℕ) (s₁ s₂ : ℂ)
    (hc₁ : D₁.FamOK F o₁) (hc₂ : D₂.FamOK F o₂) (hbd : D₁.bndData = D₂.bndData)
    (hpos : ∀ i, 0 < F.dims i)
    (hEq : Equal (F.env ks) s₁ (D₁.toNetB o₁) s₂ (D₂.toNetB o₂)) :
    DEqual (F.env ks) s₁ (D₁.expandK ks) s₂ (D₂.expandKs D₁.keySig ks) := by
  have hp : ∀ i, 0 < (F.env ks).dimv i := fun i => Fam.env_dimv_pos F ks i (hpos _)
  obtain ⟨w₁, b₁, n₁, l₁, s₁'⟩ := hc₁
  obtain ⟨w₂, b₂, n₂, l₂, -⟩ := hc₂
  exact DEqual_expandKs_of_net (WF_of_WFb w₁) (WF_of_WFb w₂) (F.env ks) o₁ o₂ s₁ s₂ b₁ b₂
    (fun n hn => NodeS_of (n₁ n hn) hp) (fun n hn => NodeS_of (n₂ n hn) hp)
    (fun j hj => labDim_of F ks _ _ _ (l₁ j hj).1 (l₁ j hj).2)
    (fun j hj => labDim_of F ks _ _ _ (l₂ j hj).1 (l₂ j hj).2)
    (fun i hi => labDim_of F ks _ _ _ (s₁' i hi).1 (s₁' i hi).2) hbd D₁.keySig hEq

end Diagram

end ArchytasZX
