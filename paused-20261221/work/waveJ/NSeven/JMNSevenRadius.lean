import Mathlib
namespace Q484.AddGauss
theorem n7_quadratic_term {K : Type*} [NormedField K] (a z : K) (r B : ℝ) (hr : 0 < r) (hz : ‖z‖ ≤ r) (t : ℕ) (ha : ‖a‖ * r ^ (t+2) ≤ B) : ‖a * z ^ (t+2)‖ ≤ B * (‖z‖ / r) ^ 2 := by
  rw [norm_mul, norm_pow, pow_add]
  calc
    _ ≤ ‖a‖ * (r ^ t * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (sq_nonneg _)) (norm_nonneg _)
    _ = ‖a‖ * r ^ (t+2) * (‖z‖ / r) ^ 2 := by rw [pow_add, div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
end Q484.AddGauss
