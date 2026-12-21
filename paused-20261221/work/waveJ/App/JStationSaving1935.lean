import JActualAppStationBounds
namespace Q484.Spectral
open Real

private theorem stationRadical1935 (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    let γ := (sqrt (1 + 4*x^2) - 1)/2
    γ ∈ Set.Icc (0 : ℝ) (1/2) ∧ x^2 / 2 ≤ γ := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4*x^2 by positivity)
  have hn := Real.sqrt_nonneg (1 + 4*x^2)
  have hb : x^2 ≤ 1/4 := by nlinarith
  have htop : sqrt (1 + 4*x^2) ≤ 2 := by nlinarith
  have hbot : 1 + x^2 ≤ sqrt (1 + 4*x^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
  dsimp only
  exact ⟨⟨by nlinarith, by linarith⟩, by linarith⟩

theorem stationSaving1935 (U : ℝ) (t : ℕ) (hu : 2 ≤ U) (ht : (t : ℝ) = U^100) :
    let γ := (sqrt (1 + 4*((U^20)⁻¹)^2) - 1)/2
    γ ∈ Set.Icc (0 : ℝ) (1/2) ∧ (1/2 : ℝ) * U^60 ≤ t * γ := by
  have hp : 0 < U := by linarith
  have hpow : (2 : ℝ) ≤ U^20 := by
    exact hu.trans (le_self_pow₀ (by linarith) (by decide))
  have hi : (U^20)⁻¹ ≤ (1 : ℝ)/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  obtain ⟨hγ, hlow⟩ := stationRadical1935 ((U^20)⁻¹) (by positivity) hi
  refine ⟨hγ, ?_⟩
  rw [ht]
  calc
    _ = U^100 * (((U^20)⁻¹)^2 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

#print axioms stationSaving1935
end Q484.Spectral
