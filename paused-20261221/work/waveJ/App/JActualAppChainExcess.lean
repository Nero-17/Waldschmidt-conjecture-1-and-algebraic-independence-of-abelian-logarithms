import Q484.Spectral.LatticeProbeTwoLosses
namespace Q484.Spectral
open Real

theorem actualChainExcess29 (a ℓ η U : ℝ) (ha : 0 ≤ a)
    (hs : a ≤ ℓ + 2 * η) (hη : 2 * η ≤ ℓ) (hU : 1 ≤ U) :
    a * log (1 + (2 : ℝ) ^ (-(350 * ℓ * (log U / log 2)) / a)) ≤
      2 * ℓ * log (1 + U ^ (-(175 : ℝ))) := by
  have hscale : a ≤ 2 * ℓ := by linarith
  have hpos := log_nonneg hU
  have hbound : 0 ≤ log (1 + U ^ (-(175 : ℝ))) :=
    log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (ha.trans hscale) hbound
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.le)
    (mul_le_mul_of_nonneg_right hscale hbound)
  apply log_le_log (by positivity)
  apply add_le_add le_rfl
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by linarith : 0 < U), Real.exp_le_exp]
  have h2 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [show log 2 * (-(350 * ℓ * (log U / log 2)) / a) =
    -(350 * ℓ * log U) / a by field_simp [h.ne', h2] <;> ring]
  apply (div_le_iff₀ h).mpr
  nlinarith [mul_le_mul_of_nonneg_right hscale hpos]

theorem actualChainGap29 (ρ A w γ t err : ℝ)
    (hr : ρ ≤ 2/3) (hA : ρ * (A-w) ≤ 1)
    (hent : (1+2*γ) * patternEntropy ρ ≤ 4)
    (hgap : 15 < t*γ/2-err)
    (hmain : (1-ρ)*(w-(w-t*γ/2+err)) ≤ ρ*(A-w)+(1+2*γ)*patternEntropy ρ) :
    False := by
  have hf : (1 : ℝ)/3 ≤ 1-ρ := by linarith
  have hp : 0 ≤ w-(w-t*γ/2+err) := by linarith
  linarith only [hgap, mul_le_mul_of_nonneg_right hf hp, hmain, hA, hent]

#print axioms actualChainExcess29
#print axioms actualChainGap29
end Q484.Spectral
