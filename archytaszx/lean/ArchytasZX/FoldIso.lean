/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.FamDiagram
import ArchytasZX.Iso

/-!
# Diagrams equal up to node ids and boundary order

`isoOK X O π po pi`: `X` with its node ids renamed by `π` has `O`'s nodes and wires up to order
(each wire's two ports ordered by `keyLe`), and `X`'s outputs read at `po` and inputs at `pi` are
`O`'s, `po` and `pi` permutations. `fold_deq`: checked diagrams with isomorphic networks
(`isoOK` of `Iso.lean`) are `DEqual`.
-/

namespace ArchytasZX

namespace Diagram

/-- The node id `x` renamed by the pairs `π` (unchanged off its keys). -/
def renId (π : List (ℕ × ℕ)) (x : ℕ) : ℕ := (π.lookup x).getD x

/-- The port `p` with its node renamed by `π`. -/
def renPort (π : List (ℕ × ℕ)) (p : Port) : Port := ⟨renId π p.node, p.out, p.pos⟩

/-- The wire `w` renamed by `π`, its two ports in `keyLe` order. -/
def renWire (π : List (ℕ × ℕ)) (w : Port × Port) : Port × Port :=
  let a := renPort π w.1
  let b := renPort π w.2
  if keyLe a b then (a, b) else (b, a)

/-- The wire `w` with its two ports in `keyLe` order. -/
def normWire (w : Port × Port) : Port × Port := renWire [] w

/-- `X` renamed by `π` is `O` up to node and wire order, with `X`'s outputs at `po` and inputs
at `pi` in `O`'s boundary order. -/
def isoOK (X O : Diagram) (π : List (ℕ × ℕ)) (po pi : List ℕ) : Bool :=
  (X.nodes.map fun n => { n with id := renId π n.id }).isPerm O.nodes &&
    (X.wires.map (renWire π)).isPerm (O.wires.map normWire) &&
    po.isPerm (List.range X.outs.length) && pi.isPerm (List.range X.ins.length) &&
    po.map (fun j => renPort π (X.outs.getD j Port.dflt)) == O.outs &&
    pi.map (fun j => renPort π (X.ins.getD j Port.dflt)) == O.ins

/-- `X` with its outputs read at `po` and inputs at `pi`. -/
def permB (po pi : List ℕ) (X : Diagram) : Diagram :=
  { X with outs := po.map fun j => X.outs.getD j Port.dflt,
           ins := pi.map fun j => X.ins.getD j Port.dflt }

end Diagram

/-- Two checked diagrams whose networks are isomorphic (`Iso.lean`) are the same tensor. -/
theorem fold_deq {E : Env} {L : List (ℕ × ℕ)} {o₁ o₂ : ℕ} {X O : Diagram} {πN : List (ℕ × ℕ)}
    {p : List ℕ} (s : ℂ) (hL : E.labs = L) (hX : X.check L o₁ = true) (hO : O.check L o₂ = true)
    (hN : isoOK L (X.toNet o₁) (O.toNet o₂) πN p = true) : DEqual E s X s O :=
  (DEqual_iff hL hX hO).2 (iso E s _ _ πN p (hL ▸ hN))

end ArchytasZX
