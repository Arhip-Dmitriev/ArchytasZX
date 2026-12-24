/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FoldIso
import ArchytasZX.DiagramBridge

/-!
# Fold checks in linear time

`famExpand_links`: with no pair boxes or indices, `famExpand` is the plain expansion and its link
wires. `Diagram.isoF` and `netF` check `Diagram.isoOK` and `isoOK` through masks of the renaming's
keys (`maskOf`), packed tables of its values and of the label table (`DBridge.ent`), and given node
and wire orders. `fold_main` and `fold_deq_lit` read `isoOK` and `DEqual` of `F.famExpand k` from
these checks on the expansion written out.
-/

namespace ArchytasZX

open DBridge

/-- The mask with the bits `ls`. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | l :: ls => 2 ^ l ||| maskOf ls

theorem maskOf_testBit (x : ℕ) : ∀ ls : List ℕ, (maskOf ls).testBit x = decide (x ∈ ls)
  | [] => by simp [maskOf]
  | l :: ls => by
    rw [maskOf, Nat.testBit_lor, Nat.testBit_two_pow, maskOf_testBit x ls]
    by_cases h : l = x
    · simp [h]
    · simp [h, Ne.symm h]

/-- The packed table read at the bits of `M`, else `d`. -/
def tabAt (b R M x d : ℕ) : ℕ := if M.testBit x then ent b R x else d

/-- `M` is the mask of the keys of `π`, distinct, and `R` its table. -/
def tabOK (b R M : ℕ) (π : List (ℕ × ℕ)) : Bool :=
  nodupB (π.map Prod.fst) 0 && maskOf (π.map Prod.fst) == M && π.all fun q => ent b R q.1 == q.2

theorem tabOK_lookup {b R M : ℕ} {π : List (ℕ × ℕ)} (h : tabOK b R M π = true) (x d : ℕ) :
    (π.lookup x).getD d = tabAt b R M x d := by
  simp only [tabOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, rfl⟩, ht⟩ := h
  rw [tabAt, maskOf_testBit]
  by_cases hx : x ∈ π.map Prod.fst
  · obtain ⟨⟨a, c⟩, hm, rfl⟩ := List.mem_map.1 hx
    rw [DBridge.lookup_of_mem π (nodupB_ok _ 0 hn).1 a c hm]
    simp [hx, ht _ hm]
  · have : π.lookup x = none := List.lookup_eq_none_iff.2 fun p hp => by
      simpa using fun e : x = p.1 => hx (e ▸ List.mem_map_of_mem hp)
    simp [this, hx]

theorem ren_lookup (x : ℕ) : ∀ π : List (ℕ × ℕ), ren π x = (π.lookup x).getD x
  | [] => rfl
  | (a, c) :: π => by
    rw [ren, List.lookup_cons, ren_lookup x π]
    by_cases h : x = a
    · simp [h]
    · simp [h, beq_false_of_ne h]

/-- `xs` and `ys` are as many, `ys` distinct and among `xs`. -/
def permM (xs ys : List ℕ) : Bool :=
  xs.length == ys.length && nodupB ys 0 && match maskOf xs with
    | 0 => ys.isEmpty
    | m + 1 => ys.all (m + 1).testBit

theorem permM_ok {xs ys : List ℕ} (h : permM xs ys = true) : ys.Perm xs := by
  simp only [permM, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hn⟩, hs⟩ := h
  have hs' : ∀ y ∈ ys, (maskOf xs).testBit y = true := by
    revert hs
    cases maskOf xs with
    | zero => intro h; simp [List.isEmpty_iff.1 h]
    | succ m => exact fun h => List.all_eq_true.1 h
  refine ((nodupB_ok _ 0 hn).1.subperm fun y hy => ?_).perm_of_length_le hl.le
  simpa [maskOf_testBit] using hs' y hy

theorem perm_getD {α : Type} (l : List α) (d : α) (p : List ℕ) (h : p.Perm (List.range l.length)) :
    (p.map fun i => l.getD i d).Perm l := by
  refine (h.map _).trans (List.Perm.of_eq ?_)
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getElem?_eq_getElem h₂]

/-! ## Diagrams -/

namespace Diagram

/-- `renPort` through a table. -/
def renPortT (b R M : ℕ) (p : Port) : Port := ⟨tabAt b R M p.node p.node, p.out, p.pos⟩

/-- `renWire` through a table. -/
def renWireT (b R M : ℕ) (w : Port × Port) : Port × Port :=
  let a := renPortT b R M w.1
  let c := renPortT b R M w.2
  if keyLe a c then (a, c) else (c, a)

/-- A node no diagram check reads. -/
def dnone : DNode := ⟨0, .I, 0, 0, [], []⟩

/-- `isoOK` with `O`'s nodes at `X`'s positions `p`, its wires at `q`, and `π` as the table `R`. -/
def isoF (X O : Diagram) (π : List (ℕ × ℕ)) (po pi p q : List ℕ) (b R M : ℕ) : Bool :=
  tabOK b R M π && permM (List.range X.nodes.length) p && permM (List.range X.wires.length) q &&
    permM (List.range X.outs.length) po && permM (List.range X.ins.length) pi &&
    p.map (fun i => let n := X.nodes.getD i dnone; { n with id := tabAt b R M n.id n.id }) == O.nodes &&
    q.map (fun i => renWireT b R M (X.wires.getD i (Port.dflt, Port.dflt))) == O.wires.map normWire &&
    po.map (fun j => renPortT b R M (X.outs.getD j Port.dflt)) == O.outs &&
    pi.map (fun j => renPortT b R M (X.ins.getD j Port.dflt)) == O.ins

theorem isoF_ok {X O : Diagram} {π : List (ℕ × ℕ)} {po pi p q : List ℕ} {b R M : ℕ}
    (h : isoF X O π po pi p q b R M = true) : isoOK X O π po pi = true := by
  simp only [isoF, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hp⟩, hq⟩, hpo⟩, hpi⟩, hN⟩, hW⟩, hO⟩, hI⟩ := h
  have hr : ∀ x, renId π x = tabAt b R M x x := fun x => tabOK_lookup ht x x
  have hrp : renPort π = renPortT b R M := funext fun x => by simp [renPort, renPortT, hr]
  have hrw : renWire π = renWireT b R M := funext fun x => by simp [renWire, renWireT, hrp]
  simp only [isoOK, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, hrp, hrw, hr]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, permM_ok hpo⟩, permM_ok hpi⟩, hO⟩, hI⟩
  · rw [← hN]
    have := (perm_getD X.nodes dnone p (permM_ok hp)).map
      fun n : DNode => { n with id := tabAt b R M n.id n.id }
    rw [List.map_map] at this
    exact this.symm
  · rw [← hW]
    have := (perm_getD X.wires (Port.dflt, Port.dflt) q (permM_ok hq)).map (renWireT b R M)
    rw [List.map_map] at this
    exact this.symm

end Diagram

/-! ## Networks -/

/-- `isoOK` through the table `R` of `π` and the table `T` of `labs`. -/
def netF (labs : List (ℕ × ℕ)) (A B : Net) (π : List (ℕ × ℕ)) (p : List ℕ) (b R M T ML MI : ℕ) :
    Bool :=
  tabOK b R M π && tabOK b T ML labs && maskOf A.int == MI &&
    permM (π.map Prod.fst) (π.map Prod.snd) &&
    A.nodes.all (fun n => n.labels.all fun x => MI.testBit x || !M.testBit x) &&
    A.int.all (fun x => tabAt b T ML (tabAt b R M x x) 0 == tabAt b T ML x 0) &&
    A.bnd == B.bnd && permM (A.int.map fun x => tabAt b R M x x) B.int &&
    permM (List.range A.nodes.length) p && p.length == B.nodes.length &&
    (List.zip p B.nodes).all fun q =>
      nodeEquiv ((A.nodes.getD q.1 Node.none).rename fun x => tabAt b R M x x) q.2

theorem ren_keys {b R M : ℕ} {π : List (ℕ × ℕ)} (h : tabOK b R M π = true) :
    (π.map Prod.fst).map (ren π) = π.map Prod.snd := by
  simp only [tabOK, Bool.and_eq_true] at h
  have hn := (nodupB_ok _ 0 h.1.1).1
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  simp [ren_lookup, DBridge.lookup_of_mem π hn q.1 q.2 hq]

theorem netF_ok {labs : List (ℕ × ℕ)} {A B : Net} {π : List (ℕ × ℕ)} {p : List ℕ}
    {b R M T ML MI : ℕ} (h : netF labs A B π p b R M T ML MI = true) :
    isoOK labs A B π p = true := by
  simp only [netF, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hL⟩, hMI⟩, hK⟩, hf⟩, hd⟩, hb⟩, hi⟩, hp⟩, hl⟩, hn⟩ := h
  have hr : ren π = fun x => tabAt b R M x x := funext fun x => by
    rw [ren_lookup, tabOK_lookup ht]
  have hlab : ∀ x, labIdx labs x = tabAt b T ML x 0 := fun x => tabOK_lookup hL x 0
  have hkeys := ren_keys ht
  have htM : ∀ x, M.testBit x = decide (x ∈ π.map Prod.fst) := by
    simp only [tabOK, Bool.and_eq_true, beq_iff_eq] at ht
    rw [← ht.1.2]
    exact fun x => maskOf_testBit x _
  have hnd : (π.map Prod.fst).Nodup := by
    simp only [tabOK, Bool.and_eq_true] at ht
    exact (nodupB_ok _ 0 ht.1.1).1
  have hpp := permM_ok hp
  have hlen : (p.map fun j => (A.nodes.map (Node.rename (ren π))).getD j Node.none) =
      p.map fun j => (A.nodes.getD j Node.none).rename (ren π) := by
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < A.nodes.length := by simpa using hpp.subset hj
    simp [List.getElem?_eq_getElem hj']
  simp only [isoOK, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hnd, ?_⟩, ?_⟩, ?_⟩, hb⟩, ?_⟩, ?_⟩, by simpa using hl⟩, ?_⟩
  · rw [hkeys]; exact permM_ok hK
  · refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨n, hn', hx'⟩ := List.mem_flatMap.1 hx
    have := List.all_eq_true.1 (List.all_eq_true.1 hf n hn') x hx'
    rwa [htM, ← hMI, maskOf_testBit] at this
  · refine List.all_eq_true.2 fun x hx => ?_
    rw [hlab, hlab, hr]
    exact List.all_eq_true.1 hd x hx
  · rw [hr]; exact permM_ok hi
  · exact perm_getD _ _ p (by simpa using hpp)
  · rw [hlen, List.zip_map_left, List.all_map, hr]
    exact hn

/-! ## Folded diagrams -/

namespace FamDiagram

/-- With no pair boxes or indices, `famExpand` is the plain expansion and its link wires. -/
theorem famExpand_links (F : FamDiagram) (n : ℕ) (hp : F.pairs = []) (hph : F.ph = [])
    (hd : F.dim = []) (hl : F.legs = []) :
    F.famExpand n = { F.X n with wires := (F.X n).wires ++ F.links.flatMap (F.linkWires n) } := by
  have hm : F.mv n = id := funext (mv_plain n hp)
  have hn : F.node n = id := funext (node_plain n hp hph hd hl)
  simp only [famExpand, hp, List.zipIdx_nil, List.flatMap_nil, List.append_nil, hm, hn, id,
    List.map_id]
  simp only [Prod.mk.eta, List.map_id']

end FamDiagram

/-- `DEqual` of `X` at the boundary orders `po`, `pi` and `O`, from their networks `A` and `B`
checked by `bridgeD` and `netF`. -/
theorem fold_deqF {E : Env} {L : List (ℕ × ℕ)} {o₁ o₂ : ℕ} {X O : Diagram} {A B : Net}
    {πN : List (ℕ × ℕ)} {p : List ℕ} {P K b W₁ W₂ R M T ML MI : ℕ} (s : ℂ) (hL : E.labs = L)
    (hX : bridgeD P K b o₁ W₁ T X A L = true) (hO : bridgeD P K b o₂ W₂ T O B L = true)
    (hN : netF L A B πN p b R M T ML MI = true) : DEqual E s X s O :=
  have h₁ := bridgeD_ok P K b o₁ W₁ T X A L hX
  have h₂ := bridgeD_ok P K b o₂ W₂ T O B L hO
  fold_deq s hL h₁.1 h₂.1 (h₁.2.symm ▸ h₂.2.symm ▸ netF_ok hN)

end ArchytasZX
