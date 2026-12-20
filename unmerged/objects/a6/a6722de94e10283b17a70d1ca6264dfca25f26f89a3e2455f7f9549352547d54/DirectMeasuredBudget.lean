import Q484.SignedFull.DirectMeasuredWord

namespace Q484.MovingCompare

theorem measured_word_budget {N u len : ℕ} {arch W : ℝ} (hd : N ≤ 2^(u/2))
    (ha : 0 ≤ arch) (hw : (len:ℝ)*((u:ℝ)+arch+1) ≤ W) :
    ((N:ℝ)*(2:ℝ)^arch+1)^len ≤ (2:ℝ)^W := by
  have hn : (N:ℝ) ≤ (2:ℝ)^(u:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.div_le_self u 2))
  have ht : (1:ℝ) ≤ (2:ℝ)^((u:ℝ)+arch) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hb : (N:ℝ)*(2:ℝ)^arch+1 ≤ (2:ℝ)^((u:ℝ)+arch+1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^arch)
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,ht]
  refine (pow_le_pow_left₀ (by positivity) hb len).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm _ (len:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw

#print axioms measured_word_budget
end Q484.MovingCompare
