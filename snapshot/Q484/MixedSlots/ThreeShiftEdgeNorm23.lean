import Q484.MixedSlots.ThreeShiftEdgeBlock23

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftEdgeNorm23 {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (edge : Finset I)
    (rows : ∀ i j, B i j = if i ∈ edge then 0 else A i j) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  refine le_trans ?_ ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm x)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖∑ j, B i j * x j‖ ^ 2 ≤ ‖∑ j, A i j * x j‖ ^ 2
  by_cases hi : i ∈ edge
  · simpa only [rows, if_pos hi, zero_mul, Finset.sum_const_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using (sq_nonneg ‖∑ j, A i j * x j‖)
  · simp only [rows, if_neg hi, le_refl]

#print axioms threeShiftEdgeNorm23
end Q484.MixedSlots
