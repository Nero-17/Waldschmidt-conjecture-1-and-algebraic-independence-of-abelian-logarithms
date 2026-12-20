import Q484.SingleCrystal.ChainDiscThreshold
namespace Q484.JointCrystal

theorem chainNodeDisc (K : Type) [Field K] [NumberField K] {m deg : ℕ} (hm : 0 < m)
    (cost : Real.logb 2 (Module.finrank ℚ K : ℝ) +
      Real.logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
      (deg:ℝ) * Real.logb 2 (m:ℝ)) :
    Module.finrank ℚ K ≤ m^deg ∧
      |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^deg)^(Module.finrank ℚ K) := by
  have hd : (1:ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  have hn : (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' := zero_lt_one.trans_le hn
  have hd' := zero_lt_one.trans_le hd
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.logb_pow] at cost
  unfold Real.logb at cost
  constructor
  · have h := (le_add_of_nonneg_right (div_nonneg (div_nonneg
      (Real.log_nonneg hd) h2.le) hn'.le)).trans cost
    have h' := (Real.log_le_log_iff hn' (by positivity)).mp ((div_le_div_iff_of_pos_right h2).mp h)
    exact_mod_cast h'
  · have h := (le_add_of_nonneg_left (div_nonneg (Real.log_nonneg hn) h2.le)).trans cost
    apply (Real.log_le_log_iff hd' (by positivity)).mp
    rw [Real.log_pow, mul_comm]
    apply (div_le_div_iff_of_pos_right h2).mp
    rw [mul_div_right_comm]
    exact (div_le_iff₀ hn').mp h

#print axioms chainNodeDisc
end Q484.JointCrystal
