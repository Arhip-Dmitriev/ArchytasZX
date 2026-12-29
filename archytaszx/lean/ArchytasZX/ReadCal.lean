/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.BoundedWidth
import ArchytasZX.ReadCheck

/-!
# Text phases against a phase table

`cal_rules`: the phases of a text are those of a table `Cal` without parameters, compared level by
level in rational numbers.
-/

namespace ArchytasZX.Read

open Diagram BW

/-- Whether the phase class `c` agrees with the table `C` at every level. -/
def calOK (C : Cal) : PhC → Bool
  | (w, es, v, d, b) =>
    !w && phvT es v (C.dims.getD d 1) fun k => ((C.at_ b k).1 : ℚ) / (C.M : ℚ)

theorem cal_rules {C : Cal} {m : ℕ → ℕ} {cs : List PhC} (h : cs.all (calOK C) = true) :
    ∀ c ∈ cs, c.OK { C.env [] with mult := m } := by
  rintro ⟨w, es, v, d, b⟩ hc
  have h2 := List.all_eq_true.1 h _ hc
  simp only [calOK, Bool.and_eq_true, Bool.not_eq_true'] at h2
  obtain ⟨rfl, h3⟩ := h2
  exact PhC.ok_of (D := C.dims.getD d 1) (fun b k => ((C.at_ b k).1 : ℚ) / (C.M : ℚ)) rfl
    (fun k => by simp [Cal.env]) h3

end ArchytasZX.Read
