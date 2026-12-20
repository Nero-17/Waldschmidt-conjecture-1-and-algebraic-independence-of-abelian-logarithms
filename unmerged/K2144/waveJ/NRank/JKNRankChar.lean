import Q484.Charts25.CutoffBounds

namespace Q484.PositiveSection

/-- A logarithmic budget for the cutoff bound gives an absolute error
uniformly below the requested tolerance. -/
theorem cutoff_tail_threshold {M g c : ℕ} {Y T η ε : ℝ}
    (hY : 0 < Y) (hM : 0 < (M : ℝ)) (hη : 0 < η) (hε : 0 < ε)
    (budget : Real.log Y + (g : ℝ) * Real.log M + Y * T * (η ^ c)⁻¹ -
      Real.log η - Real.log ε ≤ (M : ℝ) * Real.log 2) :
    Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹) * η⁻¹ *
      (1/2 : ℝ)^M ≤ ε := by
  apply (Real.log_le_log_iff (by positivity) hε).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_inv, Real.log_pow,
    one_div, Real.log_inv]
  linarith

/-- The degree may be selected before the character is chosen. -/
theorem cutoff_tail_uniform {M g c : ℕ} {Y T η ε L : ℝ}
    (hY : 0 < Y) (hM : 0 < (M : ℝ)) (hη : 0 < η) (hε : 0 < ε)
    (hT : T ≤ L)
    (budget : Real.log Y + (g : ℝ) * Real.log M + Y * L * (η ^ c)⁻¹ -
      Real.log η - Real.log ε ≤ (M : ℝ) * Real.log 2) :
    Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹) * η⁻¹ *
      (1/2 : ℝ)^M ≤ ε := by
  apply cutoff_tail_threshold hY hM hη hε
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hY.le)
    (inv_nonneg.mpr (pow_nonneg hη.le c))
  linarith

end Q484.PositiveSection
