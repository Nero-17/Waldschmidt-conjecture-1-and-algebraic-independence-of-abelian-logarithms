import JMNRankRank

namespace Q484.TraceNext

/-- The uniform size estimate of the single-embedding proposition
supplies the strict threshold for the simultaneous disc approximation. -/
theorem finiteTier_FW_threshold {R P w B C q t logNorm logField maxNorm count : ℝ}
    (hR : 2 ≤ R) (hP : 0 < P) (hw : R ^ (-C) ≤ w)
    (ht : 0 ≤ t) (hn : 0 ≤ maxNorm) (hc : 0 ≤ count)
    (hsize : q + t * logNorm + logField + t * Real.logb 2 (2 + maxNorm) +
      Real.logb 2 (2 + count) ≤ P * R ^ (B - 1)) :
    q + t * logNorm + logField <
      w * (P * R ^ (B + C + 2)) + (1 - w) * (-(P * R ^ B)) := by
  have hr : 1 < R := by linarith
  have ha : 0 ≤ Real.logb 2 (2 + maxNorm) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have hb : 0 ≤ Real.logb 2 (2 + count) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have hbudget : q + t * logNorm + logField ≤ P * R ^ (B - 1) := by
    linarith only [hsize, mul_nonneg ht ha, hb]
  have hpow : R ^ (B - 1) < R ^ B :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  have hg : R ^ B ≤ R ^ (B + 2) - R ^ B := by
    rw [Real.rpow_add (by linarith : 0 < R), Real.rpow_two]
    have hr2 : 2 ≤ R ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hr2
      (Real.rpow_pos_of_pos (by linarith : 0 < R) B).le]
  exact (hbudget.trans_lt (mul_lt_mul_of_pos_left (hpow.trans_le hg) hP)).trans_le
    (finiteTier_weighted_log_radius (B := B) hr hP hw).2

end Q484.TraceNext
