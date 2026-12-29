/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ReadSym

/-!
# The fit of a text with links at open dimensions

`Src.fitBy eq` is `Src.fit` with `eq` in place of the test that both ends of a link have one
dimension; `ends_of` gives `Src.fit` from `Src.fitBy` and the equal dimensions as a list.
-/

namespace ArchytasZX.Read

/-- `Src.fit` with the test `eq` for the dimensions at the ends of a link. -/
def Src.fitBy (eq : Port → Port → Bool) (s : Src) : Bool :=
  let copies (p : Port) : Bool := match (s.nodes.find? (·.id = p.node)).map (fun n : DNode => n.kind) with
    | some .Z | some .X | some .ZW => true
    | some .W => p.out
    | _ => false
  let within (b : DBox) (p : Port) : Bool := b.nodes.contains p.node
  let link (p : Port) : Bool := s.links.any fun l => l.2.1 = p ∨ l.2.2 = p
  let leaves (b : DBox) (p q : Port) : Bool := !within b p || within b q || copies q || link p
  let legs := s.nodes.flatMap fun n => legsOn true n ++ legsOn false n
  decide (s.each.map (·.1)).Nodup && (s.each.all fun e => (s.boxes[e.1]?).any (·.ports.isEmpty)) &&
    decide (s.links.flatMap fun l => [l.2.1, l.2.2]).Nodup && decide (s.boxes.flatMap (·.nodes)).Nodup &&
    decide (s.boxes.flatMap (·.ports)).Nodup &&
    (s.boxes.all fun b => b.ports.all fun p => copies p && (s.boxes.all fun c => !within c p) &&
      s.wires.all fun w => w.1 ≠ p ∧ w.2 ≠ p) &&
    (s.boxes.all fun b => s.wires.all fun w => leaves b w.1 w.2 && leaves b w.2 w.1) &&
    s.links.all fun l => (l.2.1.out != l.2.2.out) && legs.contains l.2.1 && legs.contains l.2.2 &&
      eq l.2.1 l.2.2 && match s.boxes[l.1]? with
      | some b => within b l.2.1 && within b l.2.2 && if s.loops.contains l.1 then
          s.wires.contains l.2 || s.wires.contains l.2.swap
        else s.wires.all fun w =>
          !(within b w.1 && within b w.2) || [w.1, w.2].all fun p => p ≠ l.2.1 ∧ p ≠ l.2.2
      | none => false

theorem fit_by (s : Src) : s.fit = s.fitBy fun p q => Nat.beq (s.dia.portDim p) (s.dia.portDim q) := rfl

theorem fit_of {s : Src} (h : s.fitBy (fun _ _ => true) = true)
    (e : s.links.map (fun l => s.dia.portDim l.2.1) = s.links.map fun l => s.dia.portDim l.2.2) :
    s.fit = true := by
  rw [fit_by]
  unfold Src.fitBy at h ⊢
  simp only at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.2 fun l hl => ?_⟩
  have h' := List.all_eq_true.1 h.2 l hl
  have hb : Nat.beq (s.dia.portDim l.2.1) (s.dia.portDim l.2.2) = true := by
    rw [Nat.beq_eq]; exact List.map_inj_left.1 e l hl
  rw [hb]
  exact h'

/-- The ends of a text whose dimensions are open. -/
theorem ends_of {s : Src} (h : (s.outs.all (·.out) && s.ins.all (!·.out) && s.fitBy fun _ _ => true) = true)
    (e : s.links.map (fun l => s.dia.portDim l.2.1) = s.links.map fun l => s.dia.portDim l.2.2) :
    (s.outs.all (·.out) && s.ins.all (!·.out) && s.fit) = true := by
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, fit_of h.2 e⟩

end ArchytasZX.Read
