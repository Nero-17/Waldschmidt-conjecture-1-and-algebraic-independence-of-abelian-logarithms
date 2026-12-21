import Q484.SignedFull.DirectPsiRawRecv

namespace Q484.Signed.Direct

theorem directPsiRawRecvCost {bits D J : ℕ} {δ H M Y : ℝ}
    (hd : 0 < δ) (hH : 1 ≤ H) (hb : (bits:ℝ) ≤ Y/4)
    (hh : H ≤ Real.exp M) (hi : 1/δ ≤ Real.exp M)
    (hm : ((D:ℝ)+J)*M ≤ Y/4) :
    (2:ℝ)^bits * H^D / δ^J ≤ (2:ℝ)^Y := by
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hY : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) bits]
  have hH₀ : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hdiv : 1 / δ^J = (1/δ)^J := by rw [div_pow,one_pow]
  rw [div_eq_mul_one_div, hdiv]
  refine (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_iff_le_exp hH₀ |>.mpr hh)
    (Nat.cast_nonneg (α := ℝ) D)
  have h₃ := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (by positivity : 0 < 1/δ)).mpr hi)
    (Nat.cast_nonneg (α := ℝ) J)
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Y - bits by linarith)]

#print axioms directPsiRawRecvCost
end Q484.Signed.Direct
