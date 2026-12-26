/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Read
import ArchytasZX.ReadMatch

/-!
# Names to places

`fin_ren`: a text without boxes that names the node at place `i` by `ν i` and lists every leg is
finished by `Src.fin` to the diagram on places.
-/

namespace ArchytasZX.Read

theorem all_map {α β γ : Type} {f : β → Option γ} {g : α → β} {h : α → γ} :
    ∀ l : List α, (∀ a ∈ l, f (g a) = some (h a)) → all f (l.map g) = some (l.map h)
  | [], _ => rfl
  | a :: l, H => by
    simp only [List.map_cons, all, H a List.mem_cons_self, Option.bind_some,
      all_map l fun b hb => H b (List.mem_cons_of_mem _ hb), Option.map_some]

/-- The text of `s` with the node at place `i` called `ν i`. -/
def Src.ren (ν : ℕ → ℕ) (s : Src) : Src :=
  { s with
    nodes := s.nodes.map fun n => { n with id := ν n.id }
    wires := s.wires.map fun w => (renP ν w.1, renP ν w.2)
    outs := s.outs.map (renP ν)
    ins := s.ins.map (renP ν) }

theorem idxOf_ren {ν : ℕ → ℕ} {n : ℕ} (hν : ∀ i < n, ∀ j < n, ν i = ν j → i = j) {i : ℕ}
    (hi : i < n) : ((List.range n).map ν).idxOf? (ν i) = some i := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simpa using hi, by simp, fun j hj => ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  intro e
  have e' : ν j = ν i := by simpa using e
  have := hν j (by omega) i hi e'
  omega

/-- The legs on the side `o` that no boundary line `O`, `I` and no wire of `s` names, in node order. -/
def Src.free (s : Src) (O I : List Port) (o : Bool) : List Port :=
  (s.nodes.flatMap (legsOn o)).filter fun p =>
    decide (p ∉ O ++ I ++ s.wires.flatMap fun w => [w.1, w.2])

/-- `fin_ren` for a text that lists the outputs `O` and the inputs `I`; a side without its line takes
the free legs. -/
theorem fin_ren_free {ν : ℕ → ℕ} {s : Src} {O I : List Port} (hnm : ∀ n ∈ s.nodes, named (ν n.id) = true) (hid : s.nodes.map (·.id) = List.range s.nodes.length)
    (hν : ∀ i < s.nodes.length, ∀ j < s.nodes.length, ν i = ν j → i = j)
    (hb : s.boxes = []) (hl : s.links = []) (he : s.each = [])
    (hio : s.io.Nodup) (hsc : s.scalar.length ≤ 1)
    (hw : ∀ w ∈ s.wires, w.1.node < s.nodes.length ∧ w.2.node < s.nodes.length)
    (hO : ∀ p ∈ O, p.node < s.nodes.length) (hI : ∀ p ∈ I, p.node < s.nodes.length)
    (hG : ∀ w ∈ s.wires, ¬ ((s.nodes[w.1.node]?.map (·.kind)) = some .G ∧
      (s.nodes[w.2.node]?.map (·.kind)) = some .G))
    (ho : (if true ∈ s.io then O else s.free O I true) = s.outs)
    (hi : (if false ∈ s.io then I else s.free O I false) = s.ins) :
    (Src.ren ν { s with outs := O, ins := I }).fin = some s := by
  set a : Src := { s with outs := O, ins := I } with ha
  have hns : (a.ren ν).nodes.map (·.id) = (List.range s.nodes.length).map ν := by
    rw [← hid]; simp [Src.ren, ha, Function.comp_def]
  have hpt : ∀ p : Port, p.node < s.nodes.length →
      ((((List.range s.nodes.length).map ν).idxOf? (renP ν p).node).map
        ({ renP ν p with node := · } : ℕ → Port)) = some p := fun p hp => by
    rw [show (renP ν p).node = ν p.node from rfl, idxOf_ren hν hp]; rfl
  have hnd : ((List.range s.nodes.length).map ν).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    exact fun a ha b hb h => hν a (List.mem_range.1 ha) b (List.mem_range.1 hb) h
  have hN : (a.ren ν).nodes.zipIdx.map (fun q => ({ q.1 with id := q.2 } : DNode)) = s.nodes := by
    apply List.ext_getElem (by simp [Src.ren, ha])
    intro i h1 h2
    have h3 : s.nodes[i].id = i := by
      have := congrArg (·[i]?) hid
      simpa [h2] using this
    simp only [Src.ren, ha, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    conv_rhs => rw [← show ({ s.nodes[i] with id := s.nodes[i].id } : DNode) = s.nodes[i] from rfl, h3]
  have hW : all (fun w : Port × Port =>
      ((((List.range s.nodes.length).map ν).idxOf? w.1.node).map ({ w.1 with node := · } : ℕ → Port)).bind
        fun a => ((((List.range s.nodes.length).map ν).idxOf? w.2.node).map
          ({ w.2 with node := · } : ℕ → Port)).map (a, ·)) (a.ren ν).wires = some s.wires := by
    have := all_map (f := fun w : Port × Port =>
      ((((List.range s.nodes.length).map ν).idxOf? w.1.node).map ({ w.1 with node := · } : ℕ → Port)).bind
        fun a => ((((List.range s.nodes.length).map ν).idxOf? w.2.node).map
          ({ w.2 with node := · } : ℕ → Port)).map (a, ·))
      (g := fun w => (renP ν w.1, renP ν w.2)) (h := id) s.wires fun w h => by
        simp only [hpt _ (hw w h).1, hpt _ (hw w h).2, Option.bind_some, Option.map_some, id]
    simpa [Src.ren, ha] using this
  have hP : ∀ l : List Port, (∀ p ∈ l, p.node < s.nodes.length) →
      all (fun p : Port => (((List.range s.nodes.length).map ν).idxOf? p.node).map
        ({ p with node := · } : ℕ → Port)) (l.map (renP ν)) = some l := fun l h => by
    simpa using all_map (h := id) l fun p hp => hpt p (h p hp)
  have hGG : (s.wires.any fun w => [w.1, w.2].all fun p =>
      decide (((a.ren ν).nodes[p.node]?.map (·.kind)) = some .G)) = false := by
    refine List.any_eq_false.2 fun w h => ?_
    have := hG w h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      Src.ren, ha, List.getElem?_map, Option.map_map]
    exact this
  unfold Src.fin
  simp only [hns]
  have hna : (((List.range s.nodes.length).map ν).all named &&
      ((a.ren ν).boxes.map (·.id)).all named) = true := by
    rw [show (a.ren ν).boxes = [] from hb, ← hns]
    simpa [Src.ren, ha] using hnm
  rw [if_pos ⟨hnd, by simp [Src.ren, ha, hb], hio, hsc, hna⟩, hW]
  simp only [Option.bind_some]
  rw [show (a.ren ν).outs = O.map (renP ν) from rfl, hP _ hO,
    show (a.ren ν).ins = I.map (renP ν) from rfl, hP _ hI]
  simp only [Option.bind_some]
  rw [if_neg (by rw [hGG]; simp)]
  have e1 : (a.ren ν).boxes = [] := hb
  have e2 : (a.ren ν).links = [] := hl
  have e3 : (a.ren ν).each = [] := he
  have e4 : (a.ren ν).io = s.io := rfl
  have hf : ∀ o, (s.nodes.flatMap (legsOn o)).filter
      (fun p => decide (p ∉ O ++ I ++ s.wires.flatMap fun w => [w.1, w.2])) = s.free O I o := fun o => rfl
  simp only [e1, e2, e3, e4, List.zipIdx_nil, all, Option.bind_some, Option.map_some, hN, hf, ho, hi]
  clear_value a
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := s
  simp only at hb hl he
  subst hb hl he
  subst ha
  rfl

theorem fin_ren {ν : ℕ → ℕ} {s : Src} (hnm : ∀ n ∈ s.nodes, named (ν n.id) = true) (hid : s.nodes.map (·.id) = List.range s.nodes.length)
    (hν : ∀ i < s.nodes.length, ∀ j < s.nodes.length, ν i = ν j → i = j)
    (hb : s.boxes = []) (hl : s.links = []) (he : s.each = [])
    (hio : s.io.Nodup ∧ (true ∈ s.io ∨ s.outs = []) ∧ (false ∈ s.io ∨ s.ins = []))
    (hall : ∀ n ∈ s.nodes, ∀ o, ∀ p ∈ legsOn o n,
      p ∈ s.outs ++ s.ins ++ s.wires.flatMap fun w => [w.1, w.2]) (hsc : s.scalar.length ≤ 1)
    (hw : ∀ w ∈ s.wires, w.1.node < s.nodes.length ∧ w.2.node < s.nodes.length)
    (hO : ∀ p ∈ s.outs, p.node < s.nodes.length) (hI : ∀ p ∈ s.ins, p.node < s.nodes.length)
    (hG : ∀ n ∈ s.nodes, n.kind ≠ .G) : (s.ren ν).fin = some s := by
  have hf : ∀ o, s.free s.outs s.ins o = [] := fun o => by
    refine List.filter_eq_nil_iff.2 fun p hp => ?_
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
    exact fun h => of_decide_eq_true h (hall n hn o p hp)
  refine fin_ren_free (O := s.outs) (I := s.ins) hnm hid hν hb hl he hio.1 hsc hw hO hI
    (fun w h e => ?_) ?_ ?_
  · have := hw w h
    rw [List.getElem?_eq_getElem this.1, Option.map_some, Option.some.injEq] at e
    exact hG _ (List.getElem_mem this.1) e.1
  · split_ifs with h
    · rfl
    · rw [hf]; exact (hio.2.1.resolve_left h).symm
  · split_ifs with h
    · rfl
    · rw [hf]; exact (hio.2.2.resolve_left h).symm

end ArchytasZX.Read
