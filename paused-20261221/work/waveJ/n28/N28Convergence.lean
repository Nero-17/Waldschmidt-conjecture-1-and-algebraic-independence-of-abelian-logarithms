import Mathlib

namespace Q484.N28

variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem commonSeriesDisk (columns : List (ℕ → K)) {M B : ℝ}
    (hB : 0 < B) (h : ∀ n : ℕ, ∀ u ∈ columns, ‖u n‖ ≤ M * B ^ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : K, ‖z‖ < r →
      ∀ u ∈ columns, Summable (fun n : ℕ => u n * z ^ n) := by
  refine ⟨1 / B, one_div_pos.mpr hB, ?_⟩
  intro z hz u hu
  have hq : B * ‖z‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hz
  have hs := (summable_geometric_of_lt_one
    (mul_nonneg hB.le (norm_nonneg z)) hq).mul_left M
  refine Summable.of_norm_bounded hs ?_
  intro n
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n u hu) (pow_nonneg (norm_nonneg _) _)

end Q484.N28
