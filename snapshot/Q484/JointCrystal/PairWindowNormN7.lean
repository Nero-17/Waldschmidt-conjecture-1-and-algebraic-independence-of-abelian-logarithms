import Q484.JointCrystal.PairWindowJetsN7

namespace Q484.JointCrystal

/-- The uniform exponent uses m² in place of the cutoff L, so the same
    bound applies to every conjugate and every admissible cutoff. -/
theorem pairWindowNormN7 {d m H J L : ℕ} {K U : ℝ}
    (hK : 0 ≤ K) (hm : L ≤ m^2)
    (hu : (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + K * (m:ℝ)^2) ≤ U) :
    (2 * (m:ℝ)^2 + 1)^d * 2^H ≤ Real.exp U ∧
    ((2 * (m:ℝ)^2 + 1)^d * 2^H) * (1 + K * L)^J ≤ Real.exp U := by
  have hL : (L:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hm
  have hb : ((2 * (m:ℝ)^2 + 1)^d * 2^H) * (1 + K * L)^J ≤ Real.exp U := by
    calc
      _ ≤ ((2 * (m:ℝ)^2 + 1)^d * 2^H) * (1 + K * (m:ℝ)^2)^J := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity)
          (by linarith only [mul_le_mul_of_nonneg_left hL hK]) _
      _ = Real.exp ((d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
          J * Real.log (1 + K * (m:ℝ)^2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log (by norm_num),
          Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr hu
  refine ⟨le_trans ?_ hb, hb⟩
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

#print axioms pairWindowNormN7
end Q484.JointCrystal
