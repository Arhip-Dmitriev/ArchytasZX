/-
Copyright 2026 Arkhip A. Dmitriev
Licensed under the Apache License, Version 2.0.
-/
import ArchytasZX.ChainInduct
import ArchytasZX.FuseB

/-!
# A spider fan as a chain

An X spider whose legs grow with `k` is the chain of `k` binary X spiders after a base X
spider, by X fusion along each cut label and induction on `k`; likewise for Z.
-/

namespace ArchytasZX

open Complex Finset

/-- The base spider: outputs `o` then the cut label `c`, inputs `i`, boundary `bb`. -/
def fanBase (κ : Kind) (o i bb : List ℕ) (c dz ph : ℕ) : Net := ⟨[⟨κ, o ++ [c], i, dz, ph⟩], [], bb⟩

/-- One chain copy: a binary spider from the cut label `c` to the leg `W + e` and the next cut
label `c + W`. -/
def fanCopy (κ : Kind) (W c e dz p0 : ℕ) : Net :=
  ⟨[⟨κ, [W + e, c + W], [c], dz, p0⟩], [], [c, W + e, c + W]⟩

/-- The fan spider at `k`: outputs `o`, the copy legs `W + e + j W` for `j < k`, then the open
cut label `c + k W`; inputs `i`. -/
def fanNode (κ : Kind) (W c e : ℕ) (o i : List ℕ) (dz ph k : ℕ) : Node :=
  ⟨κ, o ++ (List.range k).map (fun j => W + e + j * W) ++ [c + k * W], i, dz, ph⟩

theorem mod_cancel {W a b m n : ℕ} (ha : a < W) (hb : b < W) (h : a + m * W = b + n * W) :
    a = b := by
  have hW : 0 < W := by omega
  have := congrArg (· % W) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- The fan's open label is none of its other output labels. -/
theorem fan_fresh {W c e k : ℕ} {o : List ℕ} (hc : c < W) (he : e < W) (hec : e ≠ c)
    (ho : ∀ x ∈ o, x < W) (hco : c ∉ o) :
    c + k * W ∉ o ++ (List.range k).map (fun j => W + e + j * W) := by
  intro hm
  rcases List.mem_append.1 hm with h | h
  · rcases k with _ | k
    · simp at h; exact hco h
    · have := ho _ h; rw [Nat.succ_mul] at this; omega
  · obtain ⟨j, _, hj⟩ := List.mem_map.1 h
    exact hec (mod_cancel (m := j + 1) (n := k) he hc (by rw [Nat.succ_mul]; omega))

theorem erase_fan (W c e k : ℕ) (o : List ℕ)
    (hf : c + k * W ∉ o ++ (List.range k).map (fun j => W + e + j * W)) :
    (o ++ (List.range k).map (fun j => W + e + j * W) ++ [c + k * W]).erase (c + k * W) =
      o ++ (List.range k).map (fun j => W + e + j * W) := by
  rw [List.erase_append_right _ hf]
  simp

theorem fan_succ_outs (W c e k : ℕ) (o : List ℕ) :
    o ++ (List.range (k + 1)).map (fun j => W + e + j * W) ++ [c + (k + 1) * W] =
      o ++ (List.range k).map (fun j => W + e + j * W) ++ [W + e + k * W, c + W + k * W] := by
  rw [List.range_succ, List.map_append, Nat.succ_mul]
  simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  have : c + (k * W + W) = c + W + k * W := by omega
  rw [this]

/-- A chain of binary X spiders after a base X spider is the X spider with all their legs, at
every copy count. -/
theorem xfan_chain (E : Env) (W c e dz ph p0 : ℕ) (o i bb : List ℕ)
    (hd : 0 < E.dimv dz) (hw : ∀ k, labIdx E.labs (c + k * W) = dz)
    (hz : ∀ t, E.phase p0 t = 0)
    (hb : baseOK W [c] (fanBase .X o i bb c dz ph) = true)
    (hcp : copyOK W [c] (fanCopy .X W c e dz p0) = true)
    (hec : e ≠ c) (hco : c ∉ o) (hci : c ∉ i) :
    ∀ k, Equal E 1 (chainNet W [c] (fanBase .X o i bb c dz ph) (fun _ => fanCopy .X W c e dz p0) k)
      1 ⟨[fanNode .X W c e o i dz ph k], [],
        (chainNet W [c] (fanBase .X o i bb c dz ph) (fun _ => fanCopy .X W c e dz p0) k).bnd⟩ := by
  have hb' := hb
  have hcp' := hcp
  simp only [baseOK, fanBase, labelsOf, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hb'
  simp only [copyOK, fanCopy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcp'
  have hcW : c < W := hb'.1.2 c (by simp)
  have hlab : ∀ x ∈ o ++ [c] ++ i, x < W := fun x hx => hb'.1.1 x (by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx ⊢
    exact Or.inl (by simpa [Node.labels, or_assoc] using hx))
  have ho : ∀ x ∈ o, x < W := fun x hx => hlab x (by simp [hx])
  have hi : ∀ x ∈ i, x < W := fun x hx => hlab x (by simp [hx])
  have heW : e < W := by
    rcases hcp'.1 (W + e) (by simp [labelsOf, Node.labels]) with h | h
    · simp at h; omega
    · omega
  intro k
  induction k with
  | zero =>
    simp only [chainNet, fanBase, fanNode, List.range_zero, List.map_nil, List.append_nil,
      zero_mul, add_zero]
    exact Equal.refl _ _ _
  | succ k ih =>
    set B := fanBase .X o i bb c dz ph
    set Cp : ℕ → Net := fun _ => fanCopy .X W c e dz p0
    have bnds := chain_bounds W [c] B Cp hb (fun _ => hcp) k
    have hcpl : ∀ x ∈ labelsOf (Cp k).nodes ++ (Cp k).int ++ (Cp k).bnd,
        x ∈ [c] ∨ (W ≤ x ∧ x < 2 * W) := by
      have := hcp
      simp only [copyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
      exact this.1
    have A1 := plug E ((Cp k).mapL (· + k * W)).nodes (chainNet W [c] B Cp k).nodes
      [fanNode .X W c e o i dz ph k] (((Cp k).mapL (· + k * W)).int ++ [c].map (· + k * W))
      (chainNet W [c] B Cp k).int []
      ((chainNet W [c] B Cp k).bnd.filter (· ∉ [c].map (· + k * W)) ++
        ((Cp k).mapL (· + k * W)).bnd.filter (· ∉ [c].map (· + k * W)))
      (chainNet W [c] B Cp k).bnd 1 1 (Equal.toLocal E _ _ ih)
      (copy_off W k [c] _ (Cp k) bnds.1 bnds.2 hcpl) (fun _ _ h => by simp at h)
      (face_left _ _ _ _)
    have hf := fan_fresh (k := k) hcW heW hec ho hco
    have hfi : c + k * W ∉ i := by
      intro h
      have := hi _ h
      rcases k with _ | k
      · simp at h; exact hci h
      · rw [Nat.succ_mul] at this; omega
    have hWpos : 0 < W := by omega
    have F := fusionXG E [] [] [] [] ph p0 ph dz (c + k * W)
      (o ++ (List.range k).map (fun j => W + e + j * W) ++ [c + k * W]) [] i []
      [W + e + k * W, c + W + k * W] [] [c + k * W] []
      (o ++ (List.range (k + 1)).map (fun j => W + e + j * W) ++ [c + (k + 1) * W]) i
      ((chainNet W [c] B Cp (k + 1)).bnd)
      rfl rfl rfl rfl hd (by simp) (by rw [erase_fan W c e k o hf]; exact hf) hfi (by simp)
      (by simp) (by simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]; omega)
      (by simp) (by rw [erase_fan W c e k o hf, fan_succ_outs])
      (by simp) (hw k) (fun t _ => by rw [hz t, ex_zero, mul_one])
    simp only [xk, List.append_nil] at F
    have A2 := plug E [] [fanNode .X W c e o i dz ph k,
        ⟨.X, [W + e + k * W, c + W + k * W], [c + k * W], dz, p0⟩] [fanNode .X W c e o i dz ph (k + 1)]
      [] [c + k * W] [] (chainNet W [c] B Cp (k + 1)).bnd (chainNet W [c] B Cp (k + 1)).bnd 1 1 F
      (fun _ h => by simp [labelsOf] at h) (fun _ h => by simp [labelsOf] at h) (fun x hx => Or.inr hx)
    have A2' := A2.reorderL E (A' := ⟨[⟨.X, [W + e + k * W, c + W + k * W], [c + k * W], dz, p0⟩,
        fanNode .X W c e o i dz ph k], [c + k * W], (chainNet W [c] B Cp (k + 1)).bnd⟩)
      (List.Perm.swap _ _ _) (List.Perm.refl _) (List.Perm.refl _)
    have A3 := (A1.trans (by
      simpa [Cp, fanCopy, Net.mapL, Node.rename, chainNet] using A2'))
    simpa [chainNet, Cp, fanCopy, Net.mapL, Node.rename] using A3

end ArchytasZX
