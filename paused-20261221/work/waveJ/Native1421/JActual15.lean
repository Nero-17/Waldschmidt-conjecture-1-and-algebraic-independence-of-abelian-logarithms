import Mathlib
namespace Q484.Native1421
theorem boundedHeightTransfer {A H H' B E : ℝ}
    (hA : 0 ≤ A) (hH : 2 ≤ H) (hH' : 2 ≤ H')
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hbound : H' ≤ H ^ B) :
    (2 : ℝ) ^ (A * Real.log H' ^ E) ≤
      (2 : ℝ) ^ ((A * B ^ E) * Real.log H ^ E) := by
  have hlog := Real.log_le_log (by linarith : 0 < H') hbound
  rw [Real.log_rpow (by linarith : 0 < H)] at hlog
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  rw [mul_assoc A, ← Real.mul_rpow (by linarith : 0 ≤ B)
    (Real.log_nonneg (by linarith : 1 ≤ H))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hE) hA
end Q484.Native1421
