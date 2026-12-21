import Q484.Spectral.PatternEntropyThree

namespace Q484.Spectral

/-- Appendix B, lines 5123–5124 and 5233–5235. -/
theorem chain_tree_entropy_budget (L U C ρ : ℝ) (hL : 0 ≤ L)
    (hcost : L ≤ C * U) (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 2 / 3) :
    L * patternEntropy ρ ≤ (C * (Real.log 3 / Real.log 2)) * U := by
  have hp := patternEntropy_le_log_three ρ ⟨hρ, hsmall.trans (by norm_num)⟩
  have hn : 0 ≤ Real.log 3 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ L * (Real.log 3 / Real.log 2) := mul_le_mul_of_nonneg_left hp hL
    _ ≤ C * U * (Real.log 3 / Real.log 2) := mul_le_mul_of_nonneg_right hcost hn
    _ = _ := by ring

end Q484.Spectral
