/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.Read

/-!
# The diagram of a text with its discards open
-/

namespace ArchytasZX.Read

/-- A discard as a wire to a further output, any other node itself. -/
def openG (n : DNode) : DNode := if n.kind = .G then ⟨n.id, .Z, n.dim, 0, [n.dim], n.ins⟩ else n

/-- The open ends of the discards, in the order of the nodes. -/
def Src.ends (s : Src) : List Port := (s.nodes.filter (·.kind = .G)).map (⟨·.id, true, 0⟩)

/-- The diagram of the text, its discards open, their ends behind its inputs. -/
def Src.opened (s : Src) : Diagram := ⟨s.nodes.map openG, s.wires, s.outs, s.ins ++ s.ends, s.boxes⟩

end ArchytasZX.Read
