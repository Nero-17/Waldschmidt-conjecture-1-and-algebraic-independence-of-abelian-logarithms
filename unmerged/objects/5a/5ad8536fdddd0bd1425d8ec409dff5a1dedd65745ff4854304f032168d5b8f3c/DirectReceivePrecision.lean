import Q484.SignedFull.DirectSampledReceive

namespace Q484.HeightGrid.Direct

theorem sampled_receive_precision {height bits M H cost P : ℝ} {a t : ℕ}
    (hH : H ≤ (2:ℝ)^cost)
    (hbits : 41*bits + cost + M*a ≤ 40*P)
    (hheight : 41*(height+bits*t) + 40*(cost+M*a) ≤ 1600*P) :
    H*((2:ℝ)^(-40*P)*((2:ℝ)^M)^a) ≤ (2:ℝ)^(-41 * markedPrecision height bits t) := by
  refine (mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (2:ℝ)^(-40*P)*((2:ℝ)^M)^a)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  unfold markedPrecision
  rcases le_total bits ((height+bits*t)/40) with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

#print axioms sampled_receive_precision
end Q484.HeightGrid.Direct
