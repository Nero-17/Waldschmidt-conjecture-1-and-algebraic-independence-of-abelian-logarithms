import JE19Scale
namespace Q484.Tensor
open Filter
theorem perturbEventuallyE19 {m P : ℕ → ℕ} {D : ℕ → ℝ} {a : ℝ}
    (w b : ℕ) (hm : Tendsto m atTop atTop)
    (hP : ∀ᶠ j in atTop, (P j : ℝ) ≤ (m j : ℝ) * (D j) ^ (2 * a) + 1)
    (hD : ∀ᶠ j in atTop, (D j) ^ (2 * a) ≤ (m j : ℝ) / 2) :
    ∀ᶠ j in atTop, 2 * P j + (w+b+m j) ≤ 2 * (m j)^3 := by
  filter_upwards [hP,hD,hm.eventually (eventually_ge_atTop 3),
    hm.eventually (eventually_ge_atTop w),hm.eventually (eventually_ge_atTop b)]
    with j hjP hjD hj3 hjw hjb
  have h3 : (3 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hj3
  have hmul := mul_le_mul_of_nonneg_left hjD (show 0 ≤ (m j : ℝ) by positivity)
  have hsq : (P j : ℝ) ≤ (m j : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m j : ℝ) - 3)]
  exact directionScaleE19 (by exact_mod_cast hsq) hj3 hjw hjb
end Q484.Tensor
