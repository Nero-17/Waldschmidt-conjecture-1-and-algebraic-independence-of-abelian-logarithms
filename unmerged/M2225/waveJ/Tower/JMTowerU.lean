import Q484.MixedFull.PhysicalJetCorrections

namespace Q484.Mixed

/-- A single nonnegative binary exponent for both branches of the
receiving bound returned by commonPhysicalJet. -/
theorem towerPhysicalReceiveExponent (B T c : ℕ) (recvHeight : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧
      max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c) ≤ (2 : ℝ)^H := by
  let M := max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)
  have hm : 0 < M := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2^B) (le_max_left _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 0 (Real.log M / Real.log 2), le_max_left _ _, ?_⟩
  change M ≤ (2 : ℝ) ^ (max 0 (Real.log M / Real.log 2))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (Real.log_le_iff_le_exp hm).mp
  rw [mul_comm]
  exact (div_le_iff₀ hlog).mp (le_max_right _ _)

end Q484.Mixed
