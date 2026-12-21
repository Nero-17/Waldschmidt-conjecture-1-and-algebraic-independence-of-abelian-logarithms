import JXAppForward

namespace Q484.JVAppMatrix

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

/-- Input and output may use different enumerations of the Fourier blocks. -/
theorem orthogonal_block_sum {n : ι → ℕ}
    (ein : (Σ b, Fin (n b)) ≃ α) (eout : (Σ b, Fin (n b)) ≃ β)
    (x : α → ℂ) (y : β → ℂ) {K : ℝ}
    (h : ∀ b, ∑ r : Fin (n b), ‖y (eout ⟨b, r⟩)‖ ^ 2 ≤
        K ^ 2 * ∑ i : Fin (n b), ‖x (ein ⟨b, i⟩)‖ ^ 2) :
    ∑ j, ‖y j‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  classical
  rw [← Equiv.sum_comp eout (fun j => ‖y j‖ ^ 2),
      ← Equiv.sum_comp ein (fun i => ‖x i‖ ^ 2),
      Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h b

/-- A single size bound suffices even for unequal and empty blocks. -/
theorem forward_orthogonal_blocks {n : ι → ℕ} {m : ℕ} {B : ℝ}
    (ein : (Σ b, Fin (n b)) ≃ α) (eout : (Σ b, Fin (n b)) ≃ β)
    (z : ∀ b, Fin (n b) → ℂ) (x : α → ℂ) (y : β → ℂ)
    (hn : ∀ b, n b ≤ m) (hz : ∀ b i, ‖z b i‖ ≤ B)
    (hy : ∀ b r, y (eout ⟨b, r⟩) =
      ((V (z b)).mulVec (fun i => x (ein ⟨b, i⟩))) r) :
    ∑ j, ‖y j‖ ^ 2 ≤
      ((m : ℝ) * max 1 B ^ (m - 1)) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  apply orthogonal_block_sum ein eout x y
  intro b
  simp only [hy]
  refine (forward_mulVec_euclidean (hz b) (fun i => x (ein ⟨b, i⟩))).trans ?_
  have hB : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have h0 : (0 : ℝ) ≤ max 1 B := zero_le_one.trans hB
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr (hn b))
    (pow_le_pow_right₀ hB (Nat.sub_le_sub_right (hn b) 1))
    (pow_nonneg h0 _) (Nat.cast_nonneg _)

end Q484.JVAppMatrix
