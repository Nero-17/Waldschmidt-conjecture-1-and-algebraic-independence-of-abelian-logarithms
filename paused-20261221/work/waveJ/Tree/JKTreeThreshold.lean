import JTreeTransport

namespace Q484.Crystal.NeroFirstCopy
open Real

set_option maxRecDepth 4096 in
theorem selector_strict_threshold_J {U γ z w : ℝ}
    (hU : 2 ≤ U) (hg : γ ≤ 1)
    (bound : z ≤ w + 2 * (1 + 2 * γ) *
      (log (1 + (U ^ (175 : ℕ))⁻¹) / log 2)) :
    z < w + (U ^ (100 : ℕ))⁻¹ := by
  have hu : 0 < U := by linarith
  have hlog : (1 : ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hp : 0 < log 2 := by linarith
  have hn : 0 ≤ log (1 + (U ^ (175 : ℕ))⁻¹) / log 2 :=
    div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) hp.le
  have he : log (1 + (U ^ (175 : ℕ))⁻¹) / log 2 ≤
      2 * (U ^ (175 : ℕ))⁻¹ := by
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (1 + (U ^ (175 : ℕ))⁻¹) - 1 := log_le_sub_one_of_pos (by positivity)
      _ = 2 * (U ^ (175 : ℕ))⁻¹ * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hpow : 12 < U ^ (75 : ℕ) := by
    calc
      (12 : ℝ) < 2 ^ (4 : ℕ) := by norm_num
      _ ≤ U ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hU 4
      _ ≤ U ^ (75 : ℕ) := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide : 4 ≤ (75 : ℕ))
  have hs : 12 * (U ^ (175 : ℕ))⁻¹ < (U ^ (100 : ℕ))⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity),
      one_mul, show (175 : ℕ) = 75 + 100 by decide, pow_add]
    exact mul_lt_mul_of_pos_right hpow (pow_pos hu 100)
  refine bound.trans_lt (add_lt_add_of_le_of_lt le_rfl ?_)
  calc
    _ ≤ 6 * (log (1 + (U ^ (175 : ℕ))⁻¹) / log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    _ ≤ 6 * (2 * (U ^ (175 : ℕ))⁻¹) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 12 * (U ^ (175 : ℕ))⁻¹ := by ring
    _ < _ := hs

end Q484.Crystal.NeroFirstCopy
