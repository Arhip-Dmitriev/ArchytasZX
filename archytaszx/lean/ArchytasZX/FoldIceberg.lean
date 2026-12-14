import ArchytasZX.FoldIso

namespace ArchytasZX

namespace FoldIceberg

/-- The folded diagram. -/
def F : FamDiagram :=
  { base :=
    { nodes := [⟨0, .X, 0, 0, [0], []⟩, ⟨1, .X, 0, 0, [0], []⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩, ⟨3, .X, 0, 0, [0], [0, 0]⟩, ⟨10, .F, 0, 0, [0], [0]⟩, ⟨11, .Z, 0, 0, [0, 0], [0]⟩, ⟨12, .X, 0, 0, [0], [0, 0]⟩, ⟨13, .Z, 0, 0, [0, 0], [0]⟩, ⟨14, .X, 0, 0, [0], [0, 0]⟩, ⟨21, .I, 0, 0, [0], [0]⟩],
      wires := [(⟨10, true, 0⟩, ⟨11, false, 0⟩), (⟨13, true, 1⟩, ⟨14, false, 1⟩), (⟨0, true, 0⟩, ⟨10, false, 0⟩), (⟨2, true, 0⟩, ⟨14, false, 0⟩), (⟨2, true, 1⟩, ⟨3, false, 1⟩), (⟨11, true, 1⟩, ⟨12, false, 1⟩)],
      outs := [⟨21, true, 0⟩, ⟨12, true, 0⟩, ⟨14, true, 0⟩],
      ins := [⟨2, false, 0⟩],
      boxes := [⟨0, 0, none, [2, 3, 13, 14], []⟩] },
    links := [⟨⟨3, true, 0⟩, ⟨3, false, 0⟩, ⟨12, false, 0⟩, ⟨1, true, 0⟩⟩, ⟨⟨13, true, 0⟩, ⟨13, false, 0⟩, ⟨21, false, 0⟩, ⟨11, true, 0⟩⟩] }

/-- The original diagram, identities behind its boundary link ends. -/
def O : Diagram :=
  { nodes := [⟨0, .X, 0, 0, [0], []⟩, ⟨1, .X, 0, 0, [0], []⟩, ⟨2, .Z, 0, 0, [0, 0], [0]⟩, ⟨3, .X, 0, 0, [0], [0, 0]⟩, ⟨4, .Z, 0, 0, [0, 0], [0]⟩, ⟨5, .X, 0, 0, [0], [0, 0]⟩, ⟨6, .Z, 0, 0, [0, 0], [0]⟩, ⟨7, .X, 0, 0, [0], [0, 0]⟩, ⟨8, .Z, 0, 0, [0, 0], [0]⟩, ⟨9, .X, 0, 0, [0], [0, 0]⟩, ⟨10, .F, 0, 0, [0], [0]⟩, ⟨11, .Z, 0, 0, [0, 0], [0]⟩, ⟨12, .X, 0, 0, [0], [0, 0]⟩, ⟨13, .Z, 0, 0, [0, 0], [0]⟩, ⟨14, .X, 0, 0, [0], [0, 0]⟩, ⟨15, .Z, 0, 0, [0, 0], [0]⟩, ⟨16, .X, 0, 0, [0], [0, 0]⟩, ⟨17, .Z, 0, 0, [0, 0], [0]⟩, ⟨18, .X, 0, 0, [0], [0, 0]⟩, ⟨19, .Z, 0, 0, [0, 0], [0]⟩, ⟨20, .X, 0, 0, [0], [0, 0]⟩, ⟨21, .I, 0, 0, [0], [0]⟩],
    wires := [(⟨8, true, 1⟩, ⟨9, false, 1⟩), (⟨10, true, 0⟩, ⟨11, false, 0⟩), (⟨4, true, 1⟩, ⟨5, false, 1⟩), (⟨1, true, 0⟩, ⟨3, false, 0⟩), (⟨13, true, 1⟩, ⟨14, false, 1⟩), (⟨0, true, 0⟩, ⟨10, false, 0⟩), (⟨11, true, 0⟩, ⟨13, false, 0⟩), (⟨2, true, 0⟩, ⟨14, false, 0⟩), (⟨4, true, 0⟩, ⟨16, false, 0⟩), (⟨17, true, 1⟩, ⟨18, false, 1⟩), (⟨15, true, 0⟩, ⟨17, false, 0⟩), (⟨5, true, 0⟩, ⟨7, false, 0⟩), (⟨19, true, 1⟩, ⟨20, false, 1⟩), (⟨3, true, 0⟩, ⟨5, false, 0⟩), (⟨15, true, 1⟩, ⟨16, false, 1⟩), (⟨8, true, 0⟩, ⟨20, false, 0⟩), (⟨9, true, 0⟩, ⟨12, false, 0⟩), (⟨13, true, 0⟩, ⟨15, false, 0⟩), (⟨6, true, 0⟩, ⟨18, false, 0⟩), (⟨7, true, 0⟩, ⟨9, false, 0⟩), (⟨17, true, 0⟩, ⟨19, false, 0⟩), (⟨2, true, 1⟩, ⟨3, false, 1⟩), (⟨11, true, 1⟩, ⟨12, false, 1⟩), (⟨6, true, 1⟩, ⟨7, false, 1⟩), (⟨19, true, 0⟩, ⟨21, false, 0⟩)],
    outs := [⟨21, true, 0⟩, ⟨12, true, 0⟩, ⟨14, true, 0⟩, ⟨16, true, 0⟩, ⟨18, true, 0⟩, ⟨20, true, 0⟩],
    ins := [⟨2, false, 0⟩, ⟨4, false, 0⟩, ⟨6, false, 0⟩, ⟨8, false, 0⟩],
    boxes := [] }

/-- The renaming of the expansion's node ids onto `O`'s. -/
def π : List (ℕ × ℕ) := [(22, 2), (23, 3), (24, 13), (25, 14), (26, 4), (27, 5), (28, 15), (29, 16), (30, 6), (31, 7), (32, 17), (33, 18), (34, 8), (35, 9), (36, 19), (37, 20)]

/-- `F` expanded at 4 copies is `O` up to node ids and boundary order. -/
theorem main : Diagram.isoOK (F.famExpand 4) O π [0, 1, 2, 3, 4, 5] [0, 1, 2, 3] = true := by
  decide +kernel

end FoldIceberg

end ArchytasZX
