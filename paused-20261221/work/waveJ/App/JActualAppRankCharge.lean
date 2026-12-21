import JActualAppStepPrice
namespace Q484.Spectral
open Real

theorem actualRankCharge29 (U ℓ u c h r : ℝ) (hu : 2 ≤ U)
    (hc : 1 ≤ c) (hh : 0 < h) (hr : 0 ≤ r)
    (rank : r ≤ 2*c*h / U^500) (bits : logb 2 c ≤ U)
    (length : (U^4)⁻¹ ≤ ℓ) (project : ℓ-u ≤ 2*(U^20)⁻¹) :
    r = 0 ∨ ℓ*logb 2 r + 2*(U^20)⁻¹*logb 2 c ≤
      u*logb 2 c + ℓ*logb 2 h - 350*ℓ*logb 2 U := by
  rcases hr.eq_or_lt with hz | hp
  · exact Or.inl hz.symm
  right
  have pos : 0 < U := by linarith
  have cp : 0 < c := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : 0 ≤ ℓ := le_trans (by positivity) length
  have lb : 1 ≤ logb 2 U := by
    exact (le_div_iff₀ h2).mpr (by rw [one_mul]; exact log_le_log (by norm_num) hu)
  have lc : 0 ≤ logb 2 c := div_nonneg (log_nonneg hc) h2.le
  have main : logb 2 r ≤ 1 + logb 2 c + logb 2 h - 500*logb 2 U := by
    have q := div_le_div_of_nonneg_right (log_le_log hp rank) h2.le
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hh.ne',
      log_mul (by norm_num) cp.ne', log_pow, sub_div, add_div, add_div,
      div_self h2.ne', mul_div_assoc] at q
    norm_num only [Nat.cast_ofNat] at q
    exact q
  have small : (U^20)⁻¹ * U ≤ ℓ := by
    refine le_trans ?_ length
    rw [mul_comm, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)
  have cost := mul_le_mul_of_nonneg_left bits (show 0 ≤ (U^20)⁻¹ by positivity)
  linarith only [mul_le_mul_of_nonneg_left main hl, mul_le_mul_of_nonneg_right project lc,
    cost, small, mul_le_mul_of_nonneg_left lb hl, hl]

#print axioms actualRankCharge29
end Q484.Spectral
