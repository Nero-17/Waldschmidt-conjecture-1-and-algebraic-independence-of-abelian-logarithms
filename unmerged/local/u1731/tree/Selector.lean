import ScaledActual

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Real
open scoped Classical

theorem selector_original_bound_U29 {a ℓ η U w z : ℝ}
    (hU : 1 ≤ U) (hl : 0 ≤ ℓ) (ha : 0 ≤ a)
    (tree : a ≤ ℓ + 2 * η) (step : 2 * η ≤ ℓ)
    (zero : a = 0 → z ≤ w)
    (positive : 0 < a → z ≤ w + a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2)) :
    z ≤ w + 2 * ℓ * (log (1 + (U ^ (175 : ℕ))⁻¹) / log 2) := by
  have hu : 0 < U := by linarith
  have hn : 0 ≤ log (1 + (U ^ (175 : ℕ))⁻¹) / log 2 :=
    div_nonneg (log_nonneg (by simpa using (show 0 ≤ (U ^ (175 : ℕ))⁻¹ by positivity)))
      (log_nonneg (by norm_num))
  rcases ha.eq_or_lt with he | hp
  · exact (zero he.symm).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hn))
  have hscale : a ≤ 2 * ℓ := by linarith
  have he : exp (-350 * ℓ * log U / a) ≤ (U ^ (175 : ℕ))⁻¹ := by
    rw [← exp_log (show 0 < U ^ (175 : ℕ) by positivity), ← exp_neg, log_pow]
    apply exp_le_exp.mpr
    apply (div_le_iff₀ hp).mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hscale (log_nonneg hU)]
  refine (positive hp).trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith : 1 + exp (-350 * ℓ * log U / a) ≤ 1 + (U ^ (175 : ℕ))⁻¹))
      (log_nonneg (by norm_num))) ha).trans (mul_le_mul_of_nonneg_right hscale hn)

end Q484.Crystal.NeroFirstCopy
#print axioms Q484.Crystal.NeroFirstCopy.selector_original_bound_U29
