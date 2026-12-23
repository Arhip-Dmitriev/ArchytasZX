import ArchytasZX.CopyBridge

/-! An equality of two networks under an environment that keeps only the phase vectors their
nodes read. -/

namespace ArchytasZX

/-- `n` is a binder or splitter, or its phase index is in `U`. -/
def Node.readsIn (U : List ℕ) (n : Node) : Bool :=
  n.kind == .B || n.kind == .S || U.contains n.ph

theorem val_phases (E : Env) (φ : ℕ → ℕ → ℝ) (U : List ℕ) (hU : ∀ p ∈ U, φ p = E.phase p)
    (σ : ℕ → ℕ) (n : Node) (hn : n.readsIn U = true) :
    val { E with phase := φ } σ n = val E σ n := by
  simp only [Node.readsIn, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hn
  rcases hn with hk | hp
  · obtain ⟨kind, os, is, dim, ph⟩ := n
    simp only at hk
    rcases hk with rfl | rfl <;> simp only [val] <;>
      generalize os.map σ = A <;> generalize is.map σ = B <;>
      rcases A with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases B with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      rfl
  · exact val_envAt E { E with phase := φ } rfl rfl rfl σ n (hU _ hp)

theorem prodVal_phases (E : Env) (φ : ℕ → ℕ → ℝ) (U : List ℕ) (hU : ∀ p ∈ U, φ p = E.phase p)
    (ns : List Node) (h : ns.all (Node.readsIn U) = true) :
    prodVal { E with phase := φ } ns = prodVal E ns := by
  funext σ
  simp only [prodVal]
  exact congrArg List.prod
    (List.map_congr_left fun n hn => val_phases E φ U hU σ n (List.all_eq_true.1 h n hn))

/-- An equality under the phase vectors `φ` that agree with `E`'s on every index read. -/
theorem Equal.of_phases (E : Env) (φ : ℕ → ℕ → ℝ) (U : List ℕ)
    (hU : ∀ p ∈ U, φ p = E.phase p) {s t : ℂ} {A B : Net}
    (hA : A.nodes.all (Node.readsIn U) = true) (hB : B.nodes.all (Node.readsIn U) = true)
    (h : Equal { E with phase := φ } s A t B) : Equal E s A t B := by
  refine ⟨h.1, fun σ hσ => ?_⟩
  have e := h.2 σ hσ
  simp only [eval, prodVal_phases E φ U hU _ hA, prodVal_phases E φ U hU _ hB] at e
  exact e

end ArchytasZX
