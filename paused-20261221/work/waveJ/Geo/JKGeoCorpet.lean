import Q484.Corpet25.Model

namespace Q484.Main

/-- On an integral chart, the denominator of normalized homogeneous
coordinates has norm one. The unit coordinate need not be the chart index. -/
theorem corpet_integral_chart_norm {L I : Type} [NormedField L]
    (x a : I → L) (j : I)
    (unit : ∃ k, x k = 1) (bound : ‖x j‖ ≤ 1)
    (integral : ∀ k, ‖a k‖ ≤ 1) (chart : ∀ k, x k = x j * a k) :
    ‖x j‖ = 1 ∧ ∀ i, ‖x i‖ = ‖a i‖ := by
  obtain ⟨k, hk⟩ := unit
  have hj : ‖x j‖ = 1 := by
    apply le_antisymm bound
    calc
      (1 : ℝ) = ‖x k‖ := by rw [hk, norm_one]
      _ = ‖x j‖ * ‖a k‖ := by rw [chart k, norm_mul]
      _ ≤ ‖x j‖ := mul_le_of_le_one_right (norm_nonneg _) (integral k)
  refine ⟨hj, fun i => ?_⟩
  rw [chart i, norm_mul, hj, one_mul]

/-- Apply after rewriting the projective distance with reductionDistance_eq. -/
theorem corpet_integral_chart_lower {L I : Type} [NormedField L]
    (x a : I → L) (i j : I) {ε : ℝ}
    (unit : ∃ k, x k = 1) (bound : ‖x j‖ ≤ 1)
    (integral : ∀ k, ‖a k‖ ≤ 1) (chart : ∀ k, x k = x j * a k)
    (hi : x i ≠ 0) (sep : x i = 0 ∨ ε < ‖x i‖) :
    ε ≤ ‖a i‖ := by
  rw [← (corpet_integral_chart_norm x a j unit bound integral chart).2 i]
  exact (sep.resolve_left hi).le

#print axioms corpet_integral_chart_lower
end Q484.Main
