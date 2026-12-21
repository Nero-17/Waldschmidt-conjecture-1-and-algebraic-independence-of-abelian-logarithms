import Mathlib

namespace Q484.Main

/- Lines 854–862. On a ball of radius c'/M in complex dimension g,
   the volume times (M^g)^2 has a fixed positive lower bound. The
   submean inequality includes the local metric comparison factor.
   The integral is taken over this ball, bounded by the global L² mass.
   Holomorphy is needed only on the ball, hence the same argument
   applies to the correction off the tube and to the global section. -/
theorem section_submean_sq (M g : ℕ) (c volume factor integral value V : ℝ)
    (hc : 0 < c) (hf : 0 ≤ factor)
    (hv : c ≤ volume * ((M : ℝ) ^ g) ^ 2)
    (hm : volume * value ^ 2 ≤ factor * integral)
    (hi : integral ≤ V ^ 2) :
    value ^ 2 ≤ (factor / c) * ((M : ℝ) ^ g) ^ 2 * V ^ 2 := by
  calc
    value ^ 2 ≤ (factor * V ^ 2 * ((M : ℝ) ^ g) ^ 2) / c := by
      apply (le_div_iff₀ hc).2
      calc
        _ ≤ value ^ 2 * (volume * ((M : ℝ) ^ g) ^ 2) :=
          mul_le_mul_of_nonneg_left hv (sq_nonneg _)
        _ = volume * value ^ 2 * ((M : ℝ) ^ g) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (hm.trans (mul_le_mul_of_nonneg_left hi hf)) (sq_nonneg _)
    _ = _ := by ring

theorem section_submean_pointwise (M g : ℕ) (c volume factor integral value V : ℝ)
    (hc : 0 < c) (hf : 0 ≤ factor) (hV : 0 ≤ V)
    (hv : c ≤ volume * ((M : ℝ) ^ g) ^ 2)
    (hm : volume * value ^ 2 ≤ factor * integral)
    (hi : integral ≤ V ^ 2) :
    |value| ≤ Real.sqrt (factor / c) * (M : ℝ) ^ g * V := by
  have hsq := section_submean_sq M g c volume factor integral value V hc hf hv hm hi
  have h : |value| ^ 2 ≤ (Real.sqrt (factor / c) * (M : ℝ) ^ g * V) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hf hc.le)]
    exact hsq
  exact le_of_sq_le_sq h (by positivity)

end Q484.Main
