import Mathlib

namespace Q484.CompareFull

/-- Archimedean and denominator bounds for the same word budget. -/
theorem moving_joint_budget (dimension length : ℕ) (size logNorm budget : ℝ)
    (hs : 0 ≤ size)
    (h : (length : ℝ) * max (Real.log ((dimension : ℝ) * size + 1)) logNorm /
      Real.log 2 ≤ budget) :
    ((dimension : ℝ) * size + 1)^length ≤ (2 : ℝ)^budget ∧
      (length : ℝ) * logNorm ≤ budget * Real.log 2 := by
  have hmax := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp h
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg length)).trans hmax
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg length)).trans hmax

end Q484.CompareFull
