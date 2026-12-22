/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import Lean.Elab.Command

/-!
# Runs of commands

`seq_cmds .. end_seq` elaborates its commands in order as one top-level command, without info
trees; each declaration is checked by the kernel as it would be outside.
-/

namespace ArchytasZX

open Lean Elab Command in
/-- The commands in order, as one command. -/
elab "seq_cmds " cs:command* "end_seq" : command => do
  let on := (← get).infoState.enabled
  modify fun s => { s with infoState := { s.infoState with enabled := false } }
  for c in cs do elabCommand c
  modify fun s => { s with infoState := { s.infoState with enabled := on } }

end ArchytasZX
