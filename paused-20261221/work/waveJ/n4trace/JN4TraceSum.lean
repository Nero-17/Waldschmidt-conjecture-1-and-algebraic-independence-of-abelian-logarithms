import Mathlib

namespace Q484.N4

variable {E : Type*} [NormedAddCommGroup E]

theorem relative_compose (x y z : E) {a b : ℝ} (ha : 0 ≤ a)
    (hxy : ‖x - y‖ ≤ a * ‖y‖) (hyz : ‖y - z‖ ≤ b * ‖z‖) :
    ‖x - z‖ ≤ (a * (1 + b) + b) * ‖z‖ := by
  have hy : ‖y‖ ≤ (1 + b) * ‖z‖ := by
    calc
      ‖y‖ = ‖y - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ b * ‖z‖ + ‖z‖ := add_le_add hyz le_rfl
      _ = _ := by ring
  calc
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
    _ ≤ a * ((1 + b) * ‖z‖) + b * ‖z‖ :=
      add_le_add (hxy.trans (mul_le_mul_of_nonneg_left hy ha)) hyz
    _ = _ := by ring

theorem distinguished_relative (image model target : E) (U : ℕ)
    (h₁ : ‖image - model‖ ≤ ((2 : ℝ) ^ (U ^ 400))⁻¹ / 3 * ‖model‖)
    (h₂ : ‖model - target‖ ≤ ((2 : ℝ) ^ (U ^ 400))⁻¹ / 3 * ‖target‖) :
    ‖image - target‖ ≤ ((2 : ℝ) ^ (U ^ 400))⁻¹ * ‖target‖ := by
  refine (relative_compose image model target
    (a := ((2 : ℝ) ^ (U ^ 400))⁻¹ / 3) (by positivity) h₁ h₂).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : ((2 : ℝ) ^ (U ^ 400))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hp : 0 ≤ ((2 : ℝ) ^ (U ^ 400))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hp]

end Q484.N4
