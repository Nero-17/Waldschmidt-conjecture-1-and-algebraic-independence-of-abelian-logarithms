import Q484.Unnumbered.EqualSide

namespace Q484.Tensor
open Real

theorem rect_price {m shift : ℝ} (hm : 0 < m)
    (hl : 400 ≤ log m / log 2) (hs : shift ≤ 1/50) :
    ((2:ℝ) ^ Real.sqrt (log m / log 2)) ^ ((1:ℝ)/4 + shift) *
      ((2:ℝ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1) ≤ m := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hn : 0 ≤ log m / log 2 := by linarith
  have hsq := Real.sq_sqrt hn
  have hroot := Real.sqrt_nonneg (log m / log 2)
  have hsmall : 20 * Real.sqrt (log m / log 2) ≤ log m / log 2 := by
    nlinarith [sq_nonneg (Real.sqrt (log m / log 2) - 20)]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
  apply (Real.log_le_log_iff (by positivity) hm).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by norm_num), Real.log_pow, ← mul_assoc, ← add_mul]
  apply (le_div_iff₀ hp).mp
  have hf := Nat.floor_le (show 0 ≤ (19/20 : ℝ) * (log m / log 2) by positivity)
  nlinarith

#print axioms rect_price
end Q484.Tensor
