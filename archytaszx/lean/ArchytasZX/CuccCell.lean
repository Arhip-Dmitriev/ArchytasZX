import ArchytasZX.PathSumNetW
import ArchytasZX.CellEval

/-!
# The cuccaro cell (MAJ, swap, UMA) as a path-sum proof

Each network's value is its fragments' path sum over digit variables; pin steps
substitute the summed digits of one class into one variable, the reduction steps
follow, and the final comparison gives `Equal`.
-/

namespace ArchytasZX.CuccCell

open ArchytasZX ArchytasZX.PSem

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Dimension values by digit count. -/
def Δ (k : ℕ) : ℕ := 2 ^ k

/-- Phase vectors in turns. -/
noncomputable def Φ : ℕ → ℕ → ℝ
  | 1 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 2 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 3 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 4 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 5 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 6 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 7 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 8 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 9 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 10 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 11 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 12 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 13 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 14 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 15 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 16 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 17 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 18 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 19 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 20 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 21 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 22 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 23 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 24 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 25 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 26 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 27 => fun v => (([0, 1] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | 28 => fun v => (([0, 7] : List ℕ).getD v 0 : ℕ) / ((8 : ℕ) : ℝ)
  | _ => fun v => ((([] : List ℕ).getD v 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)

def labs : List (ℕ × ℕ) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (65536, 1), (65537, 1), (65538, 1), (65539, 1), (65540, 1), (65541, 1), (65542, 1), (65543, 1), (65544, 1), (65545, 1), (65546, 1), (65547, 1), (65548, 1), (65549, 1), (65550, 1), (65551, 1), (65552, 1), (65553, 1), (65554, 1), (65555, 1), (65556, 1), (65557, 1), (65558, 1), (65559, 1), (65560, 1), (65561, 1), (65562, 1), (65563, 1), (65564, 1), (65565, 1), (65566, 1), (65567, 1), (65568, 1), (65569, 1), (65570, 1), (65571, 1), (65572, 1), (65573, 1), (65574, 1), (65575, 1), (65576, 1), (65577, 1), (65578, 1), (65579, 1), (65580, 1), (65581, 1), (65582, 1), (65583, 1), (65584, 1), (65585, 1), (65586, 1), (65587, 1), (65588, 1), (65589, 1), (65590, 1), (65591, 1), (65592, 1), (65593, 1), (65594, 1), (65595, 1), (65596, 1), (65597, 1), (131072, 1), (131073, 1), (131074, 1), (131075, 1), (131076, 1), (131077, 1), (131078, 1), (131079, 1), (131080, 1), (131081, 1), (131082, 1), (131083, 1), (131084, 1), (131085, 1), (131086, 1), (131087, 1), (131088, 1), (131089, 1), (131090, 1), (131091, 1), (131092, 1), (131093, 1), (131094, 1), (131095, 1), (131096, 1), (131097, 1), (131098, 1), (131099, 1), (131100, 1), (131101, 1), (131102, 1), (131103, 1), (131104, 1), (131105, 1), (131106, 1), (131107, 1), (131108, 1), (131109, 1), (131110, 1), (131111, 1), (131112, 1), (131113, 1), (131114, 1), (131115, 1), (131116, 1), (131117, 1), (131118, 1), (131119, 1), (131120, 1), (131121, 1), (131122, 1), (131123, 1), (131124, 1), (131125, 1), (131126, 1), (131127, 1), (131128, 1), (131129, 1), (131130, 1), (131131, 1), (131132, 1), (131133, 1)]

noncomputable def E : Env := { dimv := Δ, phase := Φ, labs := labs }

def ownL : Own := [(0, (0, 0)), (1, (1, 0)), (2, (2, 0)), (3, (3, 0)), (4, (4, 0)), (5, (5, 0)), (6, (6, 0)), (7, (7, 0)), (1048576, (65536, 0)), (1048577, (65537, 0)), (8, (65538, 0)), (1048578, (65539, 0)), (1048579, (65540, 0)), (11, (65541, 0)), (20, (65542, 0)), (1048580, (65543, 0)), (1048581, (65544, 0)), (23, (65545, 0)), (1048582, (65546, 0)), (1048583, (65547, 0)), (1048584, (65548, 0)), (9, (65549, 0)), (1048585, (65550, 0)), (1048586, (65551, 0)), (1048587, (65552, 0)), (10, (65553, 0)), (1048588, (65554, 0)), (1048589, (65555, 0)), (1048590, (65556, 0)), (12, (65557, 0)), (1048591, (65558, 0)), (1048592, (65559, 0)), (1048593, (65560, 0)), (1048594, (65561, 0)), (13, (65562, 0)), (1048595, (65563, 0)), (1048596, (65564, 0)), (1048597, (65565, 0)), (1048598, (65566, 0)), (14, (65567, 0)), (15, (65568, 0)), (1048599, (65569, 0)), (1048600, (65570, 0)), (16, (65571, 0)), (1048601, (65572, 0)), (1048602, (65573, 0)), (1048603, (65574, 0)), (17, (65575, 0)), (1048604, (65576, 0)), (1048605, (65577, 0)), (1048606, (65578, 0)), (18, (65579, 0)), (1048607, (65580, 0)), (1048608, (65581, 0)), (1048609, (65582, 0)), (19, (65583, 0)), (1048610, (65584, 0)), (1048611, (65585, 0)), (1048612, (65586, 0)), (1048613, (65587, 0)), (21, (65588, 0)), (1048614, (65589, 0)), (1048615, (65590, 0)), (1048616, (65591, 0)), (1048617, (65592, 0)), (22, (65593, 0)), (1048618, (65594, 0)), (1048619, (65595, 0)), (1048620, (65596, 0)), (1048621, (65597, 0))]
def labsL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 65536, 65537, 65538, 65539, 65540, 65541, 65542, 65543, 65544, 65545, 65546, 65547, 65548, 65549, 65550, 65551, 65552, 65553, 65554, 65555, 65556, 65557, 65558, 65559, 65560, 65561, 65562, 65563, 65564, 65565, 65566, 65567, 65568, 65569, 65570, 65571, 65572, 65573, 65574, 65575, 65576, 65577, 65578, 65579, 65580, 65581, 65582, 65583, 65584, 65585, 65586, 65587, 65588, 65589, 65590, 65591, 65592, 65593, 65594, 65595, 65596, 65597]
def digTL : List (ℕ × List ℕ) := [(0, [0]), (1, [1]), (2, [2]), (3, [3]), (4, [4]), (5, [5]), (6, [6]), (7, [7]), (65536, [1048576]), (65537, [1048577]), (65538, [8]), (65539, [1048578]), (65540, [1048579]), (65541, [11]), (65542, [20]), (65543, [1048580]), (65544, [1048581]), (65545, [23]), (65546, [1048582]), (65547, [1048583]), (65548, [1048584]), (65549, [9]), (65550, [1048585]), (65551, [1048586]), (65552, [1048587]), (65553, [10]), (65554, [1048588]), (65555, [1048589]), (65556, [1048590]), (65557, [12]), (65558, [1048591]), (65559, [1048592]), (65560, [1048593]), (65561, [1048594]), (65562, [13]), (65563, [1048595]), (65564, [1048596]), (65565, [1048597]), (65566, [1048598]), (65567, [14]), (65568, [15]), (65569, [1048599]), (65570, [1048600]), (65571, [16]), (65572, [1048601]), (65573, [1048602]), (65574, [1048603]), (65575, [17]), (65576, [1048604]), (65577, [1048605]), (65578, [1048606]), (65579, [18]), (65580, [1048607]), (65581, [1048608]), (65582, [1048609]), (65583, [19]), (65584, [1048610]), (65585, [1048611]), (65586, [1048612]), (65587, [1048613]), (65588, [21]), (65589, [1048614]), (65590, [1048615]), (65591, [1048616]), (65592, [1048617]), (65593, [22]), (65594, [1048618]), (65595, [1048619]), (65596, [1048620]), (65597, [1048621])]
def digBL : DigT := (.node (.node (.node (.node (.node (.node (.node .leaf 0 [0] .leaf) 1 [1] .leaf) 2 [2] (.node .leaf 3 [3] .leaf)) 4 [4] (.node (.node .leaf 5 [5] .leaf) 6 [6] (.node .leaf 7 [7] .leaf))) 65536 [1048576] (.node (.node (.node (.node .leaf 65537 [1048577] .leaf) 65538 [8] .leaf) 65539 [1048578] (.node .leaf 65540 [1048579] .leaf)) 65541 [11] (.node (.node .leaf 65542 [20] .leaf) 65543 [1048580] (.node .leaf 65544 [1048581] .leaf)))) 65545 [23] (.node (.node (.node (.node (.node .leaf 65546 [1048582] .leaf) 65547 [1048583] .leaf) 65548 [1048584] (.node .leaf 65549 [9] .leaf)) 65550 [1048585] (.node (.node .leaf 65551 [1048586] .leaf) 65552 [1048587] (.node .leaf 65553 [10] .leaf))) 65554 [1048588] (.node (.node (.node (.node .leaf 65555 [1048589] .leaf) 65556 [1048590] .leaf) 65557 [12] (.node .leaf 65558 [1048591] .leaf)) 65559 [1048592] (.node (.node .leaf 65560 [1048593] .leaf) 65561 [1048594] (.node .leaf 65562 [13] .leaf))))) 65563 [1048595] (.node (.node (.node (.node (.node (.node .leaf 65564 [1048596] .leaf) 65565 [1048597] .leaf) 65566 [1048598] (.node .leaf 65567 [14] .leaf)) 65568 [15] (.node (.node .leaf 65569 [1048599] .leaf) 65570 [1048600] (.node .leaf 65571 [16] .leaf))) 65572 [1048601] (.node (.node (.node (.node .leaf 65573 [1048602] .leaf) 65574 [1048603] .leaf) 65575 [17] (.node .leaf 65576 [1048604] .leaf)) 65577 [1048605] (.node (.node .leaf 65578 [1048606] .leaf) 65579 [18] (.node .leaf 65580 [1048607] .leaf)))) 65581 [1048608] (.node (.node (.node (.node (.node .leaf 65582 [1048609] .leaf) 65583 [19] .leaf) 65584 [1048610] (.node .leaf 65585 [1048611] .leaf)) 65586 [1048612] (.node (.node .leaf 65587 [1048613] .leaf) 65588 [21] (.node .leaf 65589 [1048614] .leaf))) 65590 [1048615] (.node (.node (.node .leaf 65591 [1048616] .leaf) 65592 [1048617] (.node .leaf 65593 [22] .leaf)) 65594 [1048618] (.node (.node .leaf 65595 [1048619] .leaf) 65596 [1048620] (.node .leaf 65597 [1048621] .leaf))))))
def digL (l : ℕ) : List ℕ := digBL.find l

theorem digLOK : digAgree digTL digL = true := by decide +kernel

theorem ownLOK : ownOK ownL labsL digL = true :=
  ownOK_tabF ownL labsL digTL digL (by decide +kernel) digLOK

def NL : Net := ⟨[⟨.Z, [65536, 65537], [6], 1, 0⟩, ⟨.X, [65538], [5, 65537], 1, 0⟩, ⟨.Z, [65539, 65540], [65536], 1, 0⟩, ⟨.X, [65541], [4, 65540], 1, 0⟩, ⟨.F, [65542], [65539], 1, 0⟩, ⟨.Z, [65543, 65544], [65538], 1, 0⟩, ⟨.X, [65545], [65542, 65544], 1, 0⟩, ⟨.Z, [65546], [65545], 1, 1⟩, ⟨.Z, [65547, 65548], [65541], 1, 0⟩, ⟨.X, [65549], [65546, 65548], 1, 0⟩, ⟨.Z, [65550], [65549], 1, 2⟩, ⟨.Z, [65551, 65552], [65543], 1, 0⟩, ⟨.X, [65553], [65550, 65552], 1, 0⟩, ⟨.Z, [65554], [65553], 1, 3⟩, ⟨.Z, [65555, 65556], [65547], 1, 0⟩, ⟨.X, [65557], [65554, 65556], 1, 0⟩, ⟨.Z, [65558], [65551], 1, 4⟩, ⟨.Z, [65559], [65557], 1, 5⟩, ⟨.Z, [65560, 65561], [65555], 1, 0⟩, ⟨.X, [65562], [65558, 65561], 1, 0⟩, ⟨.Z, [65563], [65560], 1, 6⟩, ⟨.Z, [65564], [65562], 1, 7⟩, ⟨.Z, [65565, 65566], [65563], 1, 0⟩, ⟨.X, [65567], [65564, 65566], 1, 0⟩, ⟨.F, [3], [65559], 1, 0⟩, ⟨.F, [65568], [7], 1, 0⟩, ⟨.Z, [65569, 65570], [65567], 1, 0⟩, ⟨.X, [65571], [65568, 65570], 1, 0⟩, ⟨.Z, [65572], [65571], 1, 8⟩, ⟨.Z, [65573, 65574], [65565], 1, 0⟩, ⟨.X, [65575], [65572, 65574], 1, 0⟩, ⟨.Z, [65576], [65575], 1, 9⟩, ⟨.Z, [65577, 65578], [65569], 1, 0⟩, ⟨.X, [65579], [65576, 65578], 1, 0⟩, ⟨.Z, [65580], [65579], 1, 10⟩, ⟨.Z, [65581, 65582], [65573], 1, 0⟩, ⟨.X, [65583], [65580, 65582], 1, 0⟩, ⟨.Z, [65584], [65577], 1, 11⟩, ⟨.Z, [65585], [65583], 1, 12⟩, ⟨.Z, [65586, 65587], [65581], 1, 0⟩, ⟨.X, [65588], [65584, 65587], 1, 0⟩, ⟨.Z, [65589], [65586], 1, 13⟩, ⟨.Z, [65590], [65588], 1, 14⟩, ⟨.Z, [65591, 65592], [65589], 1, 0⟩, ⟨.X, [65593], [65590, 65592], 1, 0⟩, ⟨.F, [65594], [65585], 1, 0⟩, ⟨.Z, [2, 65595], [65594], 1, 0⟩, ⟨.X, [65596], [65591, 65595], 1, 0⟩, ⟨.Z, [0, 65597], [65596], 1, 0⟩, ⟨.X, [1], [65593, 65597], 1, 0⟩], [65536, 65537, 65538, 65539, 65540, 65541, 65542, 65543, 65544, 65545, 65546, 65547, 65548, 65549, 65550, 65551, 65552, 65553, 65554, 65555, 65556, 65557, 65558, 65559, 65560, 65561, 65562, 65563, 65564, 65565, 65566, 65567, 65568, 65569, 65570, 65571, 65572, 65573, 65574, 65575, 65576, 65577, 65578, 65579, 65580, 65581, 65582, 65583, 65584, 65585, 65586, 65587, 65588, 65589, 65590, 65591, 65592, 65593, 65594, 65595, 65596, 65597], [0, 1, 2, 3, 4, 5, 6, 7]⟩

noncomputable def qL0 : Node × Frag := (⟨.Z, [65536, 65537], [6], 1, 0⟩, zFragD digL [6] [65536, 65537, 6] [])

theorem ndL0 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL0.1 = fval 8 qL0.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [6] rfl (by decide +kernel) 65536 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL1 : Node × Frag := (⟨.X, [65538], [5, 65537], 1, 0⟩, xFragD 8 2 1 digL [] [24] [65538] [5, 65537])

theorem ndL1 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL1.1 = fval 8 qL1.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [24] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL2 : Node × Frag := (⟨.Z, [65539, 65540], [65536], 1, 0⟩, zFragD digL [65536] [65539, 65540, 65536] [])

theorem ndL2 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL2.1 = fval 8 qL2.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65536] rfl (by decide +kernel) 65539 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL3 : Node × Frag := (⟨.X, [65541], [4, 65540], 1, 0⟩, xFragD 8 2 1 digL [] [25] [65541] [4, 65540])

theorem ndL3 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL3.1 = fval 8 qL3.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [25] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL4 : Node × Frag := (⟨.F, [65542], [65539], 1, 0⟩, fFragD 8 2 1 digL 65542 65539)

theorem ndL4 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL4.1 = fval 8 qL4.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact f_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl 65542 65539 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qL5 : Node × Frag := (⟨.Z, [65543, 65544], [65538], 1, 0⟩, zFragD digL [65538] [65543, 65544, 65538] [])

theorem ndL5 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL5.1 = fval 8 qL5.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65538] rfl (by decide +kernel) 65543 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL6 : Node × Frag := (⟨.X, [65545], [65542, 65544], 1, 0⟩, xFragD 8 2 1 digL [] [26] [65545] [65542, 65544])

theorem ndL6 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL6.1 = fval 8 qL6.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [26] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL7 : Node × Frag := (⟨.Z, [65546], [65545], 1, 1⟩, zFragD digL [65545] [65546, 65545] [([23], 7)])

theorem ndL7 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL7.1 = fval 8 qL7.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65545] rfl (by decide +kernel) 65546 (by decide +kernel) 8 (by norm_num) [([23], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL8 : Node × Frag := (⟨.Z, [65547, 65548], [65541], 1, 0⟩, zFragD digL [65541] [65547, 65548, 65541] [])

theorem ndL8 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL8.1 = fval 8 qL8.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65541] rfl (by decide +kernel) 65547 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL9 : Node × Frag := (⟨.X, [65549], [65546, 65548], 1, 0⟩, xFragD 8 2 1 digL [] [27] [65549] [65546, 65548])

theorem ndL9 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL9.1 = fval 8 qL9.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [27] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL10 : Node × Frag := (⟨.Z, [65550], [65549], 1, 2⟩, zFragD digL [65549] [65550, 65549] [([9], 1)])

theorem ndL10 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL10.1 = fval 8 qL10.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65549] rfl (by decide +kernel) 65550 (by decide +kernel) 8 (by norm_num) [([9], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL11 : Node × Frag := (⟨.Z, [65551, 65552], [65543], 1, 0⟩, zFragD digL [65543] [65551, 65552, 65543] [])

theorem ndL11 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL11.1 = fval 8 qL11.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65543] rfl (by decide +kernel) 65551 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL12 : Node × Frag := (⟨.X, [65553], [65550, 65552], 1, 0⟩, xFragD 8 2 1 digL [] [28] [65553] [65550, 65552])

theorem ndL12 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL12.1 = fval 8 qL12.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [28] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL13 : Node × Frag := (⟨.Z, [65554], [65553], 1, 3⟩, zFragD digL [65553] [65554, 65553] [([10], 7)])

theorem ndL13 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL13.1 = fval 8 qL13.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65553] rfl (by decide +kernel) 65554 (by decide +kernel) 8 (by norm_num) [([10], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL14 : Node × Frag := (⟨.Z, [65555, 65556], [65547], 1, 0⟩, zFragD digL [65547] [65555, 65556, 65547] [])

theorem ndL14 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL14.1 = fval 8 qL14.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65547] rfl (by decide +kernel) 65555 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL15 : Node × Frag := (⟨.X, [65557], [65554, 65556], 1, 0⟩, xFragD 8 2 1 digL [] [29] [65557] [65554, 65556])

theorem ndL15 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL15.1 = fval 8 qL15.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [29] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL16 : Node × Frag := (⟨.Z, [65558], [65551], 1, 4⟩, zFragD digL [65551] [65558, 65551] [([1048586], 1)])

theorem ndL16 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL16.1 = fval 8 qL16.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65551] rfl (by decide +kernel) 65558 (by decide +kernel) 8 (by norm_num) [([1048586], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL17 : Node × Frag := (⟨.Z, [65559], [65557], 1, 5⟩, zFragD digL [65557] [65559, 65557] [([12], 1)])

theorem ndL17 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL17.1 = fval 8 qL17.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65557] rfl (by decide +kernel) 65559 (by decide +kernel) 8 (by norm_num) [([12], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL18 : Node × Frag := (⟨.Z, [65560, 65561], [65555], 1, 0⟩, zFragD digL [65555] [65560, 65561, 65555] [])

theorem ndL18 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL18.1 = fval 8 qL18.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65555] rfl (by decide +kernel) 65560 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL19 : Node × Frag := (⟨.X, [65562], [65558, 65561], 1, 0⟩, xFragD 8 2 1 digL [] [30] [65562] [65558, 65561])

theorem ndL19 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL19.1 = fval 8 qL19.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [30] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL20 : Node × Frag := (⟨.Z, [65563], [65560], 1, 6⟩, zFragD digL [65560] [65563, 65560] [([1048593], 1)])

theorem ndL20 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL20.1 = fval 8 qL20.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65560] rfl (by decide +kernel) 65563 (by decide +kernel) 8 (by norm_num) [([1048593], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL21 : Node × Frag := (⟨.Z, [65564], [65562], 1, 7⟩, zFragD digL [65562] [65564, 65562] [([13], 7)])

theorem ndL21 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL21.1 = fval 8 qL21.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65562] rfl (by decide +kernel) 65564 (by decide +kernel) 8 (by norm_num) [([13], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL22 : Node × Frag := (⟨.Z, [65565, 65566], [65563], 1, 0⟩, zFragD digL [65563] [65565, 65566, 65563] [])

theorem ndL22 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL22.1 = fval 8 qL22.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65563] rfl (by decide +kernel) 65565 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL23 : Node × Frag := (⟨.X, [65567], [65564, 65566], 1, 0⟩, xFragD 8 2 1 digL [] [31] [65567] [65564, 65566])

theorem ndL23 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL23.1 = fval 8 qL23.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [31] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL24 : Node × Frag := (⟨.F, [3], [65559], 1, 0⟩, fFragD 8 2 1 digL 3 65559)

theorem ndL24 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL24.1 = fval 8 qL24.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact f_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl 3 65559 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qL25 : Node × Frag := (⟨.F, [65568], [7], 1, 0⟩, fFragD 8 2 1 digL 65568 7)

theorem ndL25 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL25.1 = fval 8 qL25.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact f_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl 65568 7 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qL26 : Node × Frag := (⟨.Z, [65569, 65570], [65567], 1, 0⟩, zFragD digL [65567] [65569, 65570, 65567] [])

theorem ndL26 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL26.1 = fval 8 qL26.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65567] rfl (by decide +kernel) 65569 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL27 : Node × Frag := (⟨.X, [65571], [65568, 65570], 1, 0⟩, xFragD 8 2 1 digL [] [32] [65571] [65568, 65570])

theorem ndL27 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL27.1 = fval 8 qL27.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [32] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL28 : Node × Frag := (⟨.Z, [65572], [65571], 1, 8⟩, zFragD digL [65571] [65572, 65571] [([16], 7)])

theorem ndL28 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL28.1 = fval 8 qL28.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65571] rfl (by decide +kernel) 65572 (by decide +kernel) 8 (by norm_num) [([16], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL29 : Node × Frag := (⟨.Z, [65573, 65574], [65565], 1, 0⟩, zFragD digL [65565] [65573, 65574, 65565] [])

theorem ndL29 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL29.1 = fval 8 qL29.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65565] rfl (by decide +kernel) 65573 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL30 : Node × Frag := (⟨.X, [65575], [65572, 65574], 1, 0⟩, xFragD 8 2 1 digL [] [33] [65575] [65572, 65574])

theorem ndL30 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL30.1 = fval 8 qL30.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [33] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL31 : Node × Frag := (⟨.Z, [65576], [65575], 1, 9⟩, zFragD digL [65575] [65576, 65575] [([17], 1)])

theorem ndL31 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL31.1 = fval 8 qL31.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65575] rfl (by decide +kernel) 65576 (by decide +kernel) 8 (by norm_num) [([17], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL32 : Node × Frag := (⟨.Z, [65577, 65578], [65569], 1, 0⟩, zFragD digL [65569] [65577, 65578, 65569] [])

theorem ndL32 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL32.1 = fval 8 qL32.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65569] rfl (by decide +kernel) 65577 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL33 : Node × Frag := (⟨.X, [65579], [65576, 65578], 1, 0⟩, xFragD 8 2 1 digL [] [34] [65579] [65576, 65578])

theorem ndL33 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL33.1 = fval 8 qL33.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [34] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL34 : Node × Frag := (⟨.Z, [65580], [65579], 1, 10⟩, zFragD digL [65579] [65580, 65579] [([18], 7)])

theorem ndL34 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL34.1 = fval 8 qL34.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65579] rfl (by decide +kernel) 65580 (by decide +kernel) 8 (by norm_num) [([18], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL35 : Node × Frag := (⟨.Z, [65581, 65582], [65573], 1, 0⟩, zFragD digL [65573] [65581, 65582, 65573] [])

theorem ndL35 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL35.1 = fval 8 qL35.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65573] rfl (by decide +kernel) 65581 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL36 : Node × Frag := (⟨.X, [65583], [65580, 65582], 1, 0⟩, xFragD 8 2 1 digL [] [35] [65583] [65580, 65582])

theorem ndL36 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL36.1 = fval 8 qL36.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [35] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL37 : Node × Frag := (⟨.Z, [65584], [65577], 1, 11⟩, zFragD digL [65577] [65584, 65577] [([1048605], 1)])

theorem ndL37 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL37.1 = fval 8 qL37.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65577] rfl (by decide +kernel) 65584 (by decide +kernel) 8 (by norm_num) [([1048605], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL38 : Node × Frag := (⟨.Z, [65585], [65583], 1, 12⟩, zFragD digL [65583] [65585, 65583] [([19], 1)])

theorem ndL38 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL38.1 = fval 8 qL38.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65583] rfl (by decide +kernel) 65585 (by decide +kernel) 8 (by norm_num) [([19], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL39 : Node × Frag := (⟨.Z, [65586, 65587], [65581], 1, 0⟩, zFragD digL [65581] [65586, 65587, 65581] [])

theorem ndL39 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL39.1 = fval 8 qL39.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65581] rfl (by decide +kernel) 65586 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL40 : Node × Frag := (⟨.X, [65588], [65584, 65587], 1, 0⟩, xFragD 8 2 1 digL [] [36] [65588] [65584, 65587])

theorem ndL40 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL40.1 = fval 8 qL40.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [36] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL41 : Node × Frag := (⟨.Z, [65589], [65586], 1, 13⟩, zFragD digL [65586] [65589, 65586] [([1048612], 1)])

theorem ndL41 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL41.1 = fval 8 qL41.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65586] rfl (by decide +kernel) 65589 (by decide +kernel) 8 (by norm_num) [([1048612], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL42 : Node × Frag := (⟨.Z, [65590], [65588], 1, 14⟩, zFragD digL [65588] [65590, 65588] [([21], 7)])

theorem ndL42 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL42.1 = fval 8 qL42.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65588] rfl (by decide +kernel) 65590 (by decide +kernel) 8 (by norm_num) [([21], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL43 : Node × Frag := (⟨.Z, [65591, 65592], [65589], 1, 0⟩, zFragD digL [65589] [65591, 65592, 65589] [])

theorem ndL43 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL43.1 = fval 8 qL43.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [65589] rfl (by decide +kernel) 65591 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL44 : Node × Frag := (⟨.X, [65593], [65590, 65592], 1, 0⟩, xFragD 8 2 1 digL [] [37] [65593] [65590, 65592])

theorem ndL44 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL44.1 = fval 8 qL44.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [37] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL45 : Node × Frag := (⟨.F, [65594], [65585], 1, 0⟩, fFragD 8 2 1 digL 65594 65585)

theorem ndL45 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL45.1 = fval 8 qL45.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact f_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl 65594 65585 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qL46 : Node × Frag := (⟨.Z, [2, 65595], [65594], 1, 0⟩, zFragD digL [2] [2, 65595, 65594] [])

theorem ndL46 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL46.1 = fval 8 qL46.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [2] rfl (by decide +kernel) 2 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL47 : Node × Frag := (⟨.X, [65596], [65591, 65595], 1, 0⟩, xFragD 8 2 1 digL [] [38] [65596] [65591, 65595])

theorem ndL47 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL47.1 = fval 8 qL47.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [38] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qL48 : Node × Frag := (⟨.Z, [0, 65597], [65596], 1, 0⟩, zFragD digL [0] [0, 65597, 65596] [])

theorem ndL48 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL48.1 = fval 8 qL48.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact z_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [0] rfl (by decide +kernel) 0 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qL49 : Node × Frag := (⟨.X, [1], [65593, 65597], 1, 0⟩, xFragD 8 2 1 digL [] [39] [1] [65593, 65597])

theorem ndL49 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsL, σ l < 2 ^ (digL l).length)) :
    ArchytasZX.val E σ qL49.1 = fval 8 qL49.2 (dbits ownL σ) := by
  have hown := ownLOK
  exact x_frag_dig E σ ownL labsL digL hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [39] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def psLc0 : List (Node × Frag) := [qL0, qL1, qL2, qL3, qL4, qL5, qL6, qL7, qL8, qL9, qL10, qL11, qL12, qL13, qL14, qL15, qL16, qL17, qL18, qL19, qL20, qL21, qL22, qL23, qL24]

theorem chL0 : ∀ p ∈ psLc0, ∀ σ, (∀ l ∈ labsL, σ l < 2 ^ (digL l).length) →
    ArchytasZX.val E σ p.1 = fval 8 p.2 (dbits ownL σ) := by
  intro p hp
  simp only [psLc0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ndL0, ndL1, ndL2, ndL3, ndL4, ndL5, ndL6, ndL7, ndL8, ndL9, ndL10, ndL11, ndL12, ndL13, ndL14, ndL15, ndL16, ndL17, ndL18, ndL19, ndL20, ndL21, ndL22, ndL23, ndL24]

noncomputable def psLc1 : List (Node × Frag) := [qL25, qL26, qL27, qL28, qL29, qL30, qL31, qL32, qL33, qL34, qL35, qL36, qL37, qL38, qL39, qL40, qL41, qL42, qL43, qL44, qL45, qL46, qL47, qL48, qL49]

theorem chL1 : ∀ p ∈ psLc1, ∀ σ, (∀ l ∈ labsL, σ l < 2 ^ (digL l).length) →
    ArchytasZX.val E σ p.1 = fval 8 p.2 (dbits ownL σ) := by
  intro p hp
  simp only [psLc1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ndL25, ndL26, ndL27, ndL28, ndL29, ndL30, ndL31, ndL32, ndL33, ndL34, ndL35, ndL36, ndL37, ndL38, ndL39, ndL40, ndL41, ndL42, ndL43, ndL44, ndL45, ndL46, ndL47, ndL48, ndL49]

noncomputable def psL : List (Node × Frag) := psLc0 ++ (psLc1)

theorem netL : NetPSD E NL 8 ownL labsL digL psL where
  ownok := ownLOK
  nodes := rfl
  node := by
    intro p hp
    simp only [psL, List.mem_append] at hp
    rcases hp with h | h
    exacts [chL0 p h, chL1 p h]
  disj := disjB_pairwise _ (by decide +kernel)
  dims := dims_tabF E labsL digTL digL (by decide +kernel) digLOK
  cover := cover_of NL (by decide +kernel)
  sub := sub_of NL labsL (by decide +kernel)

theorem cL : (joinAll (psL.map Prod.snd)).c = (rt 2)⁻¹ ^ 52 := by
  rw [joinAll_c]
  simp only [psL, psLc0, psLc1, qL0, qL1, qL2, qL3, qL4, qL5, qL6, qL7, qL8, qL9, qL10, qL11, qL12, qL13, qL14, qL15, qL16, qL17, qL18, qL19, qL20, qL21, qL22, qL23, qL24, qL25, qL26, qL27, qL28, qL29, qL30, qL31, qL32, qL33, qL34, qL35, qL36, qL37, qL38, qL39, qL40, qL41, qL42, qL43, qL44, qL45, qL46, qL47, qL48, qL49, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, zFragD_c, xFragD_c, fFragD_c, bFrag_c, wFrag_c, Frag.scale_c, List.length_cons, List.length_nil]
  ring

def ownR : Own := [(0, (0, 0)), (1, (1, 0)), (2, (2, 0)), (3, (3, 0)), (4, (4, 0)), (5, (5, 0)), (6, (6, 0)), (7, (7, 0)), (1048576, (131072, 0)), (1048577, (131073, 0)), (8, (131074, 0)), (1048578, (131075, 0)), (1048579, (131076, 0)), (11, (131077, 0)), (20, (131078, 0)), (1048580, (131079, 0)), (1048581, (131080, 0)), (23, (131081, 0)), (1048582, (131082, 0)), (1048583, (131083, 0)), (1048584, (131084, 0)), (9, (131085, 0)), (1048585, (131086, 0)), (1048586, (131087, 0)), (1048587, (131088, 0)), (10, (131089, 0)), (1048588, (131090, 0)), (1048589, (131091, 0)), (1048590, (131092, 0)), (12, (131093, 0)), (1048591, (131094, 0)), (1048592, (131095, 0)), (1048593, (131096, 0)), (1048594, (131097, 0)), (13, (131098, 0)), (1048595, (131099, 0)), (1048596, (131100, 0)), (1048597, (131101, 0)), (1048598, (131102, 0)), (14, (131103, 0)), (15, (131104, 0)), (1048599, (131105, 0)), (1048600, (131106, 0)), (16, (131107, 0)), (1048601, (131108, 0)), (1048602, (131109, 0)), (1048603, (131110, 0)), (17, (131111, 0)), (1048604, (131112, 0)), (1048605, (131113, 0)), (1048606, (131114, 0)), (18, (131115, 0)), (1048607, (131116, 0)), (1048608, (131117, 0)), (1048609, (131118, 0)), (19, (131119, 0)), (1048610, (131120, 0)), (1048611, (131121, 0)), (1048612, (131122, 0)), (1048613, (131123, 0)), (21, (131124, 0)), (1048614, (131125, 0)), (1048615, (131126, 0)), (1048616, (131127, 0)), (1048617, (131128, 0)), (22, (131129, 0)), (1048618, (131130, 0)), (1048619, (131131, 0)), (1048620, (131132, 0)), (1048621, (131133, 0))]
def labsR : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 131072, 131073, 131074, 131075, 131076, 131077, 131078, 131079, 131080, 131081, 131082, 131083, 131084, 131085, 131086, 131087, 131088, 131089, 131090, 131091, 131092, 131093, 131094, 131095, 131096, 131097, 131098, 131099, 131100, 131101, 131102, 131103, 131104, 131105, 131106, 131107, 131108, 131109, 131110, 131111, 131112, 131113, 131114, 131115, 131116, 131117, 131118, 131119, 131120, 131121, 131122, 131123, 131124, 131125, 131126, 131127, 131128, 131129, 131130, 131131, 131132, 131133]
def digTR : List (ℕ × List ℕ) := [(0, [0]), (1, [1]), (2, [2]), (3, [3]), (4, [4]), (5, [5]), (6, [6]), (7, [7]), (131072, [1048576]), (131073, [1048577]), (131074, [8]), (131075, [1048578]), (131076, [1048579]), (131077, [11]), (131078, [20]), (131079, [1048580]), (131080, [1048581]), (131081, [23]), (131082, [1048582]), (131083, [1048583]), (131084, [1048584]), (131085, [9]), (131086, [1048585]), (131087, [1048586]), (131088, [1048587]), (131089, [10]), (131090, [1048588]), (131091, [1048589]), (131092, [1048590]), (131093, [12]), (131094, [1048591]), (131095, [1048592]), (131096, [1048593]), (131097, [1048594]), (131098, [13]), (131099, [1048595]), (131100, [1048596]), (131101, [1048597]), (131102, [1048598]), (131103, [14]), (131104, [15]), (131105, [1048599]), (131106, [1048600]), (131107, [16]), (131108, [1048601]), (131109, [1048602]), (131110, [1048603]), (131111, [17]), (131112, [1048604]), (131113, [1048605]), (131114, [1048606]), (131115, [18]), (131116, [1048607]), (131117, [1048608]), (131118, [1048609]), (131119, [19]), (131120, [1048610]), (131121, [1048611]), (131122, [1048612]), (131123, [1048613]), (131124, [21]), (131125, [1048614]), (131126, [1048615]), (131127, [1048616]), (131128, [1048617]), (131129, [22]), (131130, [1048618]), (131131, [1048619]), (131132, [1048620]), (131133, [1048621])]
def digBR : DigT := (.node (.node (.node (.node (.node (.node (.node .leaf 0 [0] .leaf) 1 [1] .leaf) 2 [2] (.node .leaf 3 [3] .leaf)) 4 [4] (.node (.node .leaf 5 [5] .leaf) 6 [6] (.node .leaf 7 [7] .leaf))) 131072 [1048576] (.node (.node (.node (.node .leaf 131073 [1048577] .leaf) 131074 [8] .leaf) 131075 [1048578] (.node .leaf 131076 [1048579] .leaf)) 131077 [11] (.node (.node .leaf 131078 [20] .leaf) 131079 [1048580] (.node .leaf 131080 [1048581] .leaf)))) 131081 [23] (.node (.node (.node (.node (.node .leaf 131082 [1048582] .leaf) 131083 [1048583] .leaf) 131084 [1048584] (.node .leaf 131085 [9] .leaf)) 131086 [1048585] (.node (.node .leaf 131087 [1048586] .leaf) 131088 [1048587] (.node .leaf 131089 [10] .leaf))) 131090 [1048588] (.node (.node (.node (.node .leaf 131091 [1048589] .leaf) 131092 [1048590] .leaf) 131093 [12] (.node .leaf 131094 [1048591] .leaf)) 131095 [1048592] (.node (.node .leaf 131096 [1048593] .leaf) 131097 [1048594] (.node .leaf 131098 [13] .leaf))))) 131099 [1048595] (.node (.node (.node (.node (.node (.node .leaf 131100 [1048596] .leaf) 131101 [1048597] .leaf) 131102 [1048598] (.node .leaf 131103 [14] .leaf)) 131104 [15] (.node (.node .leaf 131105 [1048599] .leaf) 131106 [1048600] (.node .leaf 131107 [16] .leaf))) 131108 [1048601] (.node (.node (.node (.node .leaf 131109 [1048602] .leaf) 131110 [1048603] .leaf) 131111 [17] (.node .leaf 131112 [1048604] .leaf)) 131113 [1048605] (.node (.node .leaf 131114 [1048606] .leaf) 131115 [18] (.node .leaf 131116 [1048607] .leaf)))) 131117 [1048608] (.node (.node (.node (.node (.node .leaf 131118 [1048609] .leaf) 131119 [19] .leaf) 131120 [1048610] (.node .leaf 131121 [1048611] .leaf)) 131122 [1048612] (.node (.node .leaf 131123 [1048613] .leaf) 131124 [21] (.node .leaf 131125 [1048614] .leaf))) 131126 [1048615] (.node (.node (.node .leaf 131127 [1048616] .leaf) 131128 [1048617] (.node .leaf 131129 [22] .leaf)) 131130 [1048618] (.node (.node .leaf 131131 [1048619] .leaf) 131132 [1048620] (.node .leaf 131133 [1048621] .leaf))))))
def digR (l : ℕ) : List ℕ := digBR.find l

theorem digROK : digAgree digTR digR = true := by decide +kernel

theorem ownROK : ownOK ownR labsR digR = true :=
  ownOK_tabF ownR labsR digTR digR (by decide +kernel) digROK

def NR : Net := ⟨[⟨.Z, [131072, 131073], [6], 1, 0⟩, ⟨.X, [131074], [5, 131073], 1, 0⟩, ⟨.Z, [131075, 131076], [131072], 1, 0⟩, ⟨.X, [131077], [4, 131076], 1, 0⟩, ⟨.F, [131078], [131075], 1, 0⟩, ⟨.Z, [131079, 131080], [131074], 1, 0⟩, ⟨.X, [131081], [131078, 131080], 1, 0⟩, ⟨.Z, [131082], [131081], 1, 15⟩, ⟨.Z, [131083, 131084], [131077], 1, 0⟩, ⟨.X, [131085], [131082, 131084], 1, 0⟩, ⟨.Z, [131086], [131085], 1, 16⟩, ⟨.Z, [131087, 131088], [131079], 1, 0⟩, ⟨.X, [131089], [131086, 131088], 1, 0⟩, ⟨.Z, [131090], [131089], 1, 17⟩, ⟨.Z, [131091, 131092], [131083], 1, 0⟩, ⟨.X, [131093], [131090, 131092], 1, 0⟩, ⟨.Z, [131094], [131087], 1, 18⟩, ⟨.Z, [131095], [131093], 1, 19⟩, ⟨.Z, [131096, 131097], [131091], 1, 0⟩, ⟨.X, [131098], [131094, 131097], 1, 0⟩, ⟨.Z, [131099], [131096], 1, 20⟩, ⟨.Z, [131100], [131098], 1, 21⟩, ⟨.Z, [131101, 131102], [131099], 1, 0⟩, ⟨.X, [131103], [131100, 131102], 1, 0⟩, ⟨.F, [3], [131095], 1, 0⟩, ⟨.F, [131104], [7], 1, 0⟩, ⟨.Z, [131105, 131106], [131103], 1, 0⟩, ⟨.X, [131107], [131104, 131106], 1, 0⟩, ⟨.Z, [131108], [131107], 1, 22⟩, ⟨.Z, [131109, 131110], [131101], 1, 0⟩, ⟨.X, [131111], [131108, 131110], 1, 0⟩, ⟨.Z, [131112], [131111], 1, 23⟩, ⟨.Z, [131113, 131114], [131105], 1, 0⟩, ⟨.X, [131115], [131112, 131114], 1, 0⟩, ⟨.Z, [131116], [131115], 1, 24⟩, ⟨.Z, [131117, 131118], [131109], 1, 0⟩, ⟨.X, [131119], [131116, 131118], 1, 0⟩, ⟨.Z, [131120], [131113], 1, 25⟩, ⟨.Z, [131121], [131119], 1, 26⟩, ⟨.Z, [131122, 131123], [131117], 1, 0⟩, ⟨.X, [131124], [131120, 131123], 1, 0⟩, ⟨.Z, [131125], [131122], 1, 27⟩, ⟨.Z, [131126], [131124], 1, 28⟩, ⟨.Z, [131127, 131128], [131125], 1, 0⟩, ⟨.X, [131129], [131126, 131128], 1, 0⟩, ⟨.F, [131130], [131121], 1, 0⟩, ⟨.Z, [2, 131131], [131130], 1, 0⟩, ⟨.X, [131132], [131127, 131131], 1, 0⟩, ⟨.Z, [0, 131133], [131132], 1, 0⟩, ⟨.X, [1], [131129, 131133], 1, 0⟩], [131072, 131073, 131074, 131075, 131076, 131077, 131078, 131079, 131080, 131081, 131082, 131083, 131084, 131085, 131086, 131087, 131088, 131089, 131090, 131091, 131092, 131093, 131094, 131095, 131096, 131097, 131098, 131099, 131100, 131101, 131102, 131103, 131104, 131105, 131106, 131107, 131108, 131109, 131110, 131111, 131112, 131113, 131114, 131115, 131116, 131117, 131118, 131119, 131120, 131121, 131122, 131123, 131124, 131125, 131126, 131127, 131128, 131129, 131130, 131131, 131132, 131133], [0, 1, 2, 3, 4, 5, 6, 7]⟩

noncomputable def qR0 : Node × Frag := (⟨.Z, [131072, 131073], [6], 1, 0⟩, zFragD digR [6] [131072, 131073, 6] [])

theorem ndR0 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR0.1 = fval 8 qR0.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [6] rfl (by decide +kernel) 131072 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR1 : Node × Frag := (⟨.X, [131074], [5, 131073], 1, 0⟩, xFragD 8 2 1 digR [] [24] [131074] [5, 131073])

theorem ndR1 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR1.1 = fval 8 qR1.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [24] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR2 : Node × Frag := (⟨.Z, [131075, 131076], [131072], 1, 0⟩, zFragD digR [131072] [131075, 131076, 131072] [])

theorem ndR2 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR2.1 = fval 8 qR2.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131072] rfl (by decide +kernel) 131075 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR3 : Node × Frag := (⟨.X, [131077], [4, 131076], 1, 0⟩, xFragD 8 2 1 digR [] [25] [131077] [4, 131076])

theorem ndR3 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR3.1 = fval 8 qR3.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [25] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR4 : Node × Frag := (⟨.F, [131078], [131075], 1, 0⟩, fFragD 8 2 1 digR 131078 131075)

theorem ndR4 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR4.1 = fval 8 qR4.2 (dbits ownR σ) := by
  have hown := ownROK
  exact f_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl 131078 131075 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qR5 : Node × Frag := (⟨.Z, [131079, 131080], [131074], 1, 0⟩, zFragD digR [131074] [131079, 131080, 131074] [])

theorem ndR5 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR5.1 = fval 8 qR5.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131074] rfl (by decide +kernel) 131079 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR6 : Node × Frag := (⟨.X, [131081], [131078, 131080], 1, 0⟩, xFragD 8 2 1 digR [] [26] [131081] [131078, 131080])

theorem ndR6 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR6.1 = fval 8 qR6.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [26] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR7 : Node × Frag := (⟨.Z, [131082], [131081], 1, 15⟩, zFragD digR [131081] [131082, 131081] [([23], 7)])

theorem ndR7 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR7.1 = fval 8 qR7.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131081] rfl (by decide +kernel) 131082 (by decide +kernel) 8 (by norm_num) [([23], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR8 : Node × Frag := (⟨.Z, [131083, 131084], [131077], 1, 0⟩, zFragD digR [131077] [131083, 131084, 131077] [])

theorem ndR8 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR8.1 = fval 8 qR8.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131077] rfl (by decide +kernel) 131083 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR9 : Node × Frag := (⟨.X, [131085], [131082, 131084], 1, 0⟩, xFragD 8 2 1 digR [] [27] [131085] [131082, 131084])

theorem ndR9 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR9.1 = fval 8 qR9.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [27] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR10 : Node × Frag := (⟨.Z, [131086], [131085], 1, 16⟩, zFragD digR [131085] [131086, 131085] [([9], 1)])

theorem ndR10 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR10.1 = fval 8 qR10.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131085] rfl (by decide +kernel) 131086 (by decide +kernel) 8 (by norm_num) [([9], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR11 : Node × Frag := (⟨.Z, [131087, 131088], [131079], 1, 0⟩, zFragD digR [131079] [131087, 131088, 131079] [])

theorem ndR11 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR11.1 = fval 8 qR11.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131079] rfl (by decide +kernel) 131087 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR12 : Node × Frag := (⟨.X, [131089], [131086, 131088], 1, 0⟩, xFragD 8 2 1 digR [] [28] [131089] [131086, 131088])

theorem ndR12 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR12.1 = fval 8 qR12.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [28] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR13 : Node × Frag := (⟨.Z, [131090], [131089], 1, 17⟩, zFragD digR [131089] [131090, 131089] [([10], 7)])

theorem ndR13 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR13.1 = fval 8 qR13.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131089] rfl (by decide +kernel) 131090 (by decide +kernel) 8 (by norm_num) [([10], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR14 : Node × Frag := (⟨.Z, [131091, 131092], [131083], 1, 0⟩, zFragD digR [131083] [131091, 131092, 131083] [])

theorem ndR14 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR14.1 = fval 8 qR14.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131083] rfl (by decide +kernel) 131091 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR15 : Node × Frag := (⟨.X, [131093], [131090, 131092], 1, 0⟩, xFragD 8 2 1 digR [] [29] [131093] [131090, 131092])

theorem ndR15 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR15.1 = fval 8 qR15.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [29] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR16 : Node × Frag := (⟨.Z, [131094], [131087], 1, 18⟩, zFragD digR [131087] [131094, 131087] [([1048586], 1)])

theorem ndR16 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR16.1 = fval 8 qR16.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131087] rfl (by decide +kernel) 131094 (by decide +kernel) 8 (by norm_num) [([1048586], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR17 : Node × Frag := (⟨.Z, [131095], [131093], 1, 19⟩, zFragD digR [131093] [131095, 131093] [([12], 1)])

theorem ndR17 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR17.1 = fval 8 qR17.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131093] rfl (by decide +kernel) 131095 (by decide +kernel) 8 (by norm_num) [([12], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR18 : Node × Frag := (⟨.Z, [131096, 131097], [131091], 1, 0⟩, zFragD digR [131091] [131096, 131097, 131091] [])

theorem ndR18 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR18.1 = fval 8 qR18.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131091] rfl (by decide +kernel) 131096 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR19 : Node × Frag := (⟨.X, [131098], [131094, 131097], 1, 0⟩, xFragD 8 2 1 digR [] [30] [131098] [131094, 131097])

theorem ndR19 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR19.1 = fval 8 qR19.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [30] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR20 : Node × Frag := (⟨.Z, [131099], [131096], 1, 20⟩, zFragD digR [131096] [131099, 131096] [([1048593], 1)])

theorem ndR20 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR20.1 = fval 8 qR20.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131096] rfl (by decide +kernel) 131099 (by decide +kernel) 8 (by norm_num) [([1048593], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR21 : Node × Frag := (⟨.Z, [131100], [131098], 1, 21⟩, zFragD digR [131098] [131100, 131098] [([13], 7)])

theorem ndR21 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR21.1 = fval 8 qR21.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131098] rfl (by decide +kernel) 131100 (by decide +kernel) 8 (by norm_num) [([13], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR22 : Node × Frag := (⟨.Z, [131101, 131102], [131099], 1, 0⟩, zFragD digR [131099] [131101, 131102, 131099] [])

theorem ndR22 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR22.1 = fval 8 qR22.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131099] rfl (by decide +kernel) 131101 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR23 : Node × Frag := (⟨.X, [131103], [131100, 131102], 1, 0⟩, xFragD 8 2 1 digR [] [31] [131103] [131100, 131102])

theorem ndR23 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR23.1 = fval 8 qR23.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [31] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR24 : Node × Frag := (⟨.F, [3], [131095], 1, 0⟩, fFragD 8 2 1 digR 3 131095)

theorem ndR24 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR24.1 = fval 8 qR24.2 (dbits ownR σ) := by
  have hown := ownROK
  exact f_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl 3 131095 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qR25 : Node × Frag := (⟨.F, [131104], [7], 1, 0⟩, fFragD 8 2 1 digR 131104 7)

theorem ndR25 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR25.1 = fval 8 qR25.2 (dbits ownR σ) := by
  have hown := ownROK
  exact f_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl 131104 7 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qR26 : Node × Frag := (⟨.Z, [131105, 131106], [131103], 1, 0⟩, zFragD digR [131103] [131105, 131106, 131103] [])

theorem ndR26 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR26.1 = fval 8 qR26.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131103] rfl (by decide +kernel) 131105 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR27 : Node × Frag := (⟨.X, [131107], [131104, 131106], 1, 0⟩, xFragD 8 2 1 digR [] [32] [131107] [131104, 131106])

theorem ndR27 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR27.1 = fval 8 qR27.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [32] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR28 : Node × Frag := (⟨.Z, [131108], [131107], 1, 22⟩, zFragD digR [131107] [131108, 131107] [([16], 7)])

theorem ndR28 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR28.1 = fval 8 qR28.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131107] rfl (by decide +kernel) 131108 (by decide +kernel) 8 (by norm_num) [([16], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR29 : Node × Frag := (⟨.Z, [131109, 131110], [131101], 1, 0⟩, zFragD digR [131101] [131109, 131110, 131101] [])

theorem ndR29 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR29.1 = fval 8 qR29.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131101] rfl (by decide +kernel) 131109 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR30 : Node × Frag := (⟨.X, [131111], [131108, 131110], 1, 0⟩, xFragD 8 2 1 digR [] [33] [131111] [131108, 131110])

theorem ndR30 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR30.1 = fval 8 qR30.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [33] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR31 : Node × Frag := (⟨.Z, [131112], [131111], 1, 23⟩, zFragD digR [131111] [131112, 131111] [([17], 1)])

theorem ndR31 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR31.1 = fval 8 qR31.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131111] rfl (by decide +kernel) 131112 (by decide +kernel) 8 (by norm_num) [([17], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR32 : Node × Frag := (⟨.Z, [131113, 131114], [131105], 1, 0⟩, zFragD digR [131105] [131113, 131114, 131105] [])

theorem ndR32 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR32.1 = fval 8 qR32.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131105] rfl (by decide +kernel) 131113 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR33 : Node × Frag := (⟨.X, [131115], [131112, 131114], 1, 0⟩, xFragD 8 2 1 digR [] [34] [131115] [131112, 131114])

theorem ndR33 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR33.1 = fval 8 qR33.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [34] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR34 : Node × Frag := (⟨.Z, [131116], [131115], 1, 24⟩, zFragD digR [131115] [131116, 131115] [([18], 7)])

theorem ndR34 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR34.1 = fval 8 qR34.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131115] rfl (by decide +kernel) 131116 (by decide +kernel) 8 (by norm_num) [([18], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR35 : Node × Frag := (⟨.Z, [131117, 131118], [131109], 1, 0⟩, zFragD digR [131109] [131117, 131118, 131109] [])

theorem ndR35 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR35.1 = fval 8 qR35.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131109] rfl (by decide +kernel) 131117 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR36 : Node × Frag := (⟨.X, [131119], [131116, 131118], 1, 0⟩, xFragD 8 2 1 digR [] [35] [131119] [131116, 131118])

theorem ndR36 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR36.1 = fval 8 qR36.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [35] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR37 : Node × Frag := (⟨.Z, [131120], [131113], 1, 25⟩, zFragD digR [131113] [131120, 131113] [([1048605], 1)])

theorem ndR37 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR37.1 = fval 8 qR37.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131113] rfl (by decide +kernel) 131120 (by decide +kernel) 8 (by norm_num) [([1048605], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR38 : Node × Frag := (⟨.Z, [131121], [131119], 1, 26⟩, zFragD digR [131119] [131121, 131119] [([19], 1)])

theorem ndR38 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR38.1 = fval 8 qR38.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131119] rfl (by decide +kernel) 131121 (by decide +kernel) 8 (by norm_num) [([19], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR39 : Node × Frag := (⟨.Z, [131122, 131123], [131117], 1, 0⟩, zFragD digR [131117] [131122, 131123, 131117] [])

theorem ndR39 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR39.1 = fval 8 qR39.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131117] rfl (by decide +kernel) 131122 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR40 : Node × Frag := (⟨.X, [131124], [131120, 131123], 1, 0⟩, xFragD 8 2 1 digR [] [36] [131124] [131120, 131123])

theorem ndR40 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR40.1 = fval 8 qR40.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [36] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR41 : Node × Frag := (⟨.Z, [131125], [131122], 1, 27⟩, zFragD digR [131122] [131125, 131122] [([1048612], 1)])

theorem ndR41 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR41.1 = fval 8 qR41.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131122] rfl (by decide +kernel) 131125 (by decide +kernel) 8 (by norm_num) [([1048612], 1)] ([0, 1] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR42 : Node × Frag := (⟨.Z, [131126], [131124], 1, 28⟩, zFragD digR [131124] [131126, 131124] [([21], 7)])

theorem ndR42 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR42.1 = fval 8 qR42.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131124] rfl (by decide +kernel) 131126 (by decide +kernel) 8 (by norm_num) [([21], 7)] ([0, 7] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR43 : Node × Frag := (⟨.Z, [131127, 131128], [131125], 1, 0⟩, zFragD digR [131125] [131127, 131128, 131125] [])

theorem ndR43 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR43.1 = fval 8 qR43.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [131125] rfl (by decide +kernel) 131127 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR44 : Node × Frag := (⟨.X, [131129], [131126, 131128], 1, 0⟩, xFragD 8 2 1 digR [] [37] [131129] [131126, 131128])

theorem ndR44 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR44.1 = fval 8 qR44.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [37] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR45 : Node × Frag := (⟨.F, [131130], [131121], 1, 0⟩, fFragD 8 2 1 digR 131130 131121)

theorem ndR45 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR45.1 = fval 8 qR45.2 (dbits ownR σ) := by
  have hown := ownROK
  exact f_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl 131130 131121 rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl 8 2 4 (by norm_num) (by norm_num) (by norm_num)

noncomputable def qR46 : Node × Frag := (⟨.Z, [2, 131131], [131130], 1, 0⟩, zFragD digR [2] [2, 131131, 131130] [])

theorem ndR46 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR46.1 = fval 8 qR46.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [2] rfl (by decide +kernel) 2 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR47 : Node × Frag := (⟨.X, [131132], [131127, 131131], 1, 0⟩, xFragD 8 2 1 digR [] [38] [131132] [131127, 131131])

theorem ndR47 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR47.1 = fval 8 qR47.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [38] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def qR48 : Node × Frag := (⟨.Z, [0, 131133], [131132], 1, 0⟩, zFragD digR [0] [0, 131133, 131132] [])

theorem ndR48 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR48.1 = fval 8 qR48.2 (dbits ownR σ) := by
  have hown := ownROK
  exact z_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [0] rfl (by decide +kernel) 0 (by decide +kernel) 8 (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def qR49 : Node × Frag := (⟨.X, [1], [131129, 131133], 1, 0⟩, xFragD 8 2 1 digR [] [39] [1] [131129, 131133])

theorem ndR49 (σ : ℕ → ℕ) (hσ : (∀ l ∈ labsR, σ l < 2 ^ (digR l).length)) :
    ArchytasZX.val E σ qR49.1 = fval 8 qR49.2 (dbits ownR σ) := by
  have hown := ownROK
  exact x_frag_dig E σ ownR labsR digR hown hσ _ rfl 1 rfl (by decide +kernel) (by decide +kernel) [39] rfl (by decide +kernel) (by decide +kernel) 8 2 4 (by norm_num) (by norm_num) (by norm_num) [] ([] : List ℕ) (fun v => rfl) (by decide +kernel) (by decide +kernel)

noncomputable def psRc0 : List (Node × Frag) := [qR0, qR1, qR2, qR3, qR4, qR5, qR6, qR7, qR8, qR9, qR10, qR11, qR12, qR13, qR14, qR15, qR16, qR17, qR18, qR19, qR20, qR21, qR22, qR23, qR24]

theorem chR0 : ∀ p ∈ psRc0, ∀ σ, (∀ l ∈ labsR, σ l < 2 ^ (digR l).length) →
    ArchytasZX.val E σ p.1 = fval 8 p.2 (dbits ownR σ) := by
  intro p hp
  simp only [psRc0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ndR0, ndR1, ndR2, ndR3, ndR4, ndR5, ndR6, ndR7, ndR8, ndR9, ndR10, ndR11, ndR12, ndR13, ndR14, ndR15, ndR16, ndR17, ndR18, ndR19, ndR20, ndR21, ndR22, ndR23, ndR24]

noncomputable def psRc1 : List (Node × Frag) := [qR25, qR26, qR27, qR28, qR29, qR30, qR31, qR32, qR33, qR34, qR35, qR36, qR37, qR38, qR39, qR40, qR41, qR42, qR43, qR44, qR45, qR46, qR47, qR48, qR49]

theorem chR1 : ∀ p ∈ psRc1, ∀ σ, (∀ l ∈ labsR, σ l < 2 ^ (digR l).length) →
    ArchytasZX.val E σ p.1 = fval 8 p.2 (dbits ownR σ) := by
  intro p hp
  simp only [psRc1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ndR25, ndR26, ndR27, ndR28, ndR29, ndR30, ndR31, ndR32, ndR33, ndR34, ndR35, ndR36, ndR37, ndR38, ndR39, ndR40, ndR41, ndR42, ndR43, ndR44, ndR45, ndR46, ndR47, ndR48, ndR49]

noncomputable def psR : List (Node × Frag) := psRc0 ++ (psRc1)

theorem netR : NetPSD E NR 8 ownR labsR digR psR where
  ownok := ownROK
  nodes := rfl
  node := by
    intro p hp
    simp only [psR, List.mem_append] at hp
    rcases hp with h | h
    exacts [chR0 p h, chR1 p h]
  disj := disjB_pairwise _ (by decide +kernel)
  dims := dims_tabF E labsR digTR digR (by decide +kernel) digROK
  cover := cover_of NR (by decide +kernel)
  sub := sub_of NR labsR (by decide +kernel)

theorem cR : (joinAll (psR.map Prod.snd)).c = (rt 2)⁻¹ ^ 52 := by
  rw [joinAll_c]
  simp only [psR, psRc0, psRc1, qR0, qR1, qR2, qR3, qR4, qR5, qR6, qR7, qR8, qR9, qR10, qR11, qR12, qR13, qR14, qR15, qR16, qR17, qR18, qR19, qR20, qR21, qR22, qR23, qR24, qR25, qR26, qR27, qR28, qR29, qR30, qR31, qR32, qR33, qR34, qR35, qR36, qR37, qR38, qR39, qR40, qR41, qR42, qR43, qR44, qR45, qR46, qR47, qR48, qR49, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, zFragD_c, xFragD_c, fFragD_c, bFrag_c, wFrag_c, Frag.scale_c, List.length_cons, List.length_nil]
  ring

def stepsL : List Step := [.front 1048582, .pin [[23]], .front 1048615, .pin [[21]], .front 1048611, .pin [[19]], .front 1048607, .pin [[18]], .front 1048604, .pin [[17]], .front 1048601, .pin [[16]], .front 1048610, .pin [[1048605]], .front 1048606, .pin [[1048599]], .front 1048605, .pin [[1048599]], .front 1048600, .pin [[14]], .front 1048599, .pin [[14]], .front 1048596, .pin [[13]], .front 1048592, .pin [[12]], .front 1048617, .pin [[1048614]], .front 1048616, .pin [[1048614]], .front 1048614, .pin [[1048612]], .front 1048613, .pin [[1048608]], .front 1048612, .pin [[1048608]], .front 1048609, .pin [[1048602]], .front 1048608, .pin [[1048602]], .front 1048603, .pin [[1048597]], .front 1048602, .pin [[1048597]], .front 1048598, .pin [[1048595]], .front 1048597, .pin [[1048595]], .front 1048595, .pin [[1048593]], .front 1048594, .pin [[1048589]], .front 1048593, .pin [[1048589]], .front 1048590, .pin [[1048583]], .front 1048589, .pin [[1048583]], .front 1048584, .pin [[11]], .front 1048583, .pin [[11]], .front 1048588, .pin [[10]], .front 1048585, .pin [[9]], .front 1048591, .pin [[1048586]], .front 1048587, .pin [[1048580]], .front 1048586, .pin [[1048580]], .front 1048581, .pin [[8]], .front 1048580, .pin [[8]], .front 1048579, .pin [[1048576]], .front 1048578, .pin [[1048576]], .front 1048577, .pin [[6]], .front 1048576, .pin [[6]], .front 1048618, .pin [[2]], .front 1048619, .pin [[2]], .front 1048620, .pin [[0]], .front 1048621, .pin [[0]], .norm, .perm [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], .front 37, .front 22, .hhPivot, .front 8, .front 26, .hhPivot, .front 9, .front 27, .hhPivot, .front 10, .front 28, .hhPivot, .front 12, .front 29, .hhPivot, .front 11, .front 30, .hhPivot, .front 14, .front 31, .hhPivot, .front 15, .front 32, .hhPivot, .front 13, .front 33, .hhPivot, .front 17, .front 34, .hhPivot, .front 16, .front 35, .hhPivot, .front 18, .front 36, .hhPivot, .front 25, .front 21, .hhPivot, .front 24, .front 20, .hhPivot, .front 19, .hhCons, .front 23, .hhCons, .front 38, .hhCons, .front 39, .hhCons, .canon 0, .canon 1, .canon 2, .canon 3]
def stepsR : List Step := [.front 1048582, .pin [[23]], .front 1048615, .pin [[21]], .front 1048611, .pin [[19]], .front 1048607, .pin [[18]], .front 1048604, .pin [[17]], .front 1048601, .pin [[16]], .front 1048610, .pin [[1048605]], .front 1048606, .pin [[1048599]], .front 1048605, .pin [[1048599]], .front 1048600, .pin [[14]], .front 1048599, .pin [[14]], .front 1048596, .pin [[13]], .front 1048592, .pin [[12]], .front 1048617, .pin [[1048614]], .front 1048616, .pin [[1048614]], .front 1048614, .pin [[1048612]], .front 1048613, .pin [[1048608]], .front 1048612, .pin [[1048608]], .front 1048609, .pin [[1048602]], .front 1048608, .pin [[1048602]], .front 1048603, .pin [[1048597]], .front 1048602, .pin [[1048597]], .front 1048598, .pin [[1048595]], .front 1048597, .pin [[1048595]], .front 1048595, .pin [[1048593]], .front 1048594, .pin [[1048589]], .front 1048593, .pin [[1048589]], .front 1048590, .pin [[1048583]], .front 1048589, .pin [[1048583]], .front 1048584, .pin [[11]], .front 1048583, .pin [[11]], .front 1048588, .pin [[10]], .front 1048585, .pin [[9]], .front 1048591, .pin [[1048586]], .front 1048587, .pin [[1048580]], .front 1048586, .pin [[1048580]], .front 1048581, .pin [[8]], .front 1048580, .pin [[8]], .front 1048579, .pin [[1048576]], .front 1048578, .pin [[1048576]], .front 1048577, .pin [[6]], .front 1048576, .pin [[6]], .front 1048618, .pin [[2]], .front 1048619, .pin [[2]], .front 1048620, .pin [[0]], .front 1048621, .pin [[0]], .norm, .perm [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], .front 37, .front 22, .hhPivot, .front 8, .front 26, .hhPivot, .front 9, .front 27, .hhPivot, .front 10, .front 28, .hhPivot, .front 12, .front 29, .hhPivot, .front 11, .front 30, .hhPivot, .front 14, .front 31, .hhPivot, .front 15, .front 32, .hhPivot, .front 13, .front 33, .hhPivot, .front 17, .front 34, .hhPivot, .front 16, .front 35, .hhPivot, .front 18, .front 36, .hhPivot, .front 25, .front 21, .hhPivot, .front 24, .front 20, .hhPivot, .front 19, .hhCons, .front 23, .hhCons, .front 38, .hhCons, .front 39, .hhCons, .canon 0, .canon 1, .canon 2, .canon 3]

theorem facL : facs stepsL = (262144 : ℂ) := by
  simp only [stepsL, facs, fac]
  ring

theorem facR : facs stepsR = (262144 : ℂ) := by
  simp only [stepsR, facs, fac]
  ring

theorem consts : ((262144 : ℂ)) * (((256 : ℂ)) * ((rt 2)⁻¹ ^ 52)) * om 8 ^ 0 =
    ((262144 : ℂ)) * (((256 : ℂ)) * ((rt 2)⁻¹ ^ 52)) * om 8 ^ 0 := by
  have key : (((67108864 : ℂ) * (((rt 2))⁻¹ ^ 52)) : ℂ) = ((67108864 : ℂ) * (((rt 2))⁻¹ ^ 52)) :=
    by ring
  linear_combination key

set_option maxHeartbeats 0 in
run_chain runL 8 stepsL (netDataD digL NL (psL.map Prod.snd)) 4
set_option maxHeartbeats 0 in
run_chain runR 8 stepsR (netDataD digR NR (psR.map Prod.snd)) 4

/-- Bit values as an assignment of the variables `0 … b - 1`. -/
def gb (v0 v1 v2 v3 v4 v5 v6 v7 : ZMod 2) (x : ℕ) : ZMod 2 := ([v0, v1, v2, v3, v4, v5, v6, v7] : List (ZMod 2)).getD x 0

theorem phase_ok : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ZMod 2,
    (∀ q ∈ runL.cons ++ runL.rows, fz (gb v0 v1 v2 v3 v4 v5 v6 v7) q = 0) →
      pn (gb v0 v1 v2 v3 v4 v5 v6 v7) runL.phase % 8 = 0 := by
  decide +kernel

/-- The network's value: its constant times the indicator of the reduced constraints and
rows at the boundary bits. -/
theorem cellEval (σ : ℕ → ℕ) (hσ : InRange E NL.bnd σ) :
    let v : ℕ → ZMod 2 := fun x => ((σ x : ℕ) : ZMod 2)
    eval E NL σ = (((262144 : ℂ)) * ((rt 2)⁻¹ ^ 52)) *
      (if ∀ q ∈ runL.cons ++ runL.rows, fz (gb (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) q = 0 then 1 else 0) := by
  intro v
  have hb : ∀ x ∈ [0, 1, 2, 3, 4, 5, 6, 7], dbits ownL (clamp NL.bnd σ) x = gb (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dbits, show List.lookup 0 ownL = some (0, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 1 ownL = some (1, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 2 ownL = some (2, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 3 ownL = some (3, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 4 ownL = some (4, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 5 ownL = some (5, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 6 ownL = some (6, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
    · rw [dbits, show List.lookup 7 ownL = some (7, 0) by decide +kernel]
      simp [clamp, NL, gb, v, digit, ZMod.natCast_mod]
  rw [netL.eval_eq σ hσ, cL, run_sound 8 (by norm_num) stepsL _ _ _ runL_ok, facL,
    val_agree 8 _ (run 8 stepsL _) [0, 1, 2, 3, 4, 5, 6, 7] _ _
      (by rw [runL_eq]; decide +kernel) (by rw [runL_eq]; decide +kernel) hb,
    val_final_one 8 (by norm_num) _ _ _ (by rw [runL_eq]; decide +kernel)
      (fun h => by
        have h' := phase_ok _ _ _ _ _ _ _ _ (by rw [← runL_eq]; exact h)
        rw [← runL_eq] at h'
        refine ⟨pn (gb (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) (run 8 stepsL (netDataD digL NL (psL.map Prod.snd))).phase / 8, ?_⟩
        push_cast
        omega)]
  rw [runL_eq]
  split_ifs <;> simp

end ArchytasZX.CuccCell
