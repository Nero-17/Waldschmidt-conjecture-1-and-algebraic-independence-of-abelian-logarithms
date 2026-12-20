import JAppLast
import JAppGrowth

namespace Q484.Appendix25

/-- Appendix B, final paragraph. For d = 2^E, the determinant bounds
exclude a linear saving in the two-site value 2 log₂(rank C). -/
theorem determinant_excludes_linear_saving (A a c : ℝ) (k : ℕ)
    (hA : 0 < A) (ha : 0 < a) (hc : 0 < c) :
    ∃ H : ℝ, ∀ h E B r : ℝ, H ≤ h →
      Real.exp (a * h) ≤ E → 0 ≤ B →
      B / E ≤ A * (1 + h) ^ k →
      (2 : ℝ) ^ (4 * E * ((2 : ℝ) ^ E - r) - B * r) ≤
        (1 + (2 : ℝ) ^ (-3 * E)) ^ ((2 : ℝ) ^ E) →
      ¬ 2 * (Real.log r / Real.log 2) ≤ 2 * E - c * E := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨H, growth⟩ := no_linear_rank_saving (4 + A) a
    (c * Real.log 2 / 2) k (by positivity) ha (by positivity)
  refine ⟨max 0 H, ?_⟩
  intro h E B r hh hE hB hpoly hdet saving
  have hnonneg : 0 ≤ h := (le_max_left _ _).trans hh
  have one : 1 ≤ E := by
    linarith [Real.add_one_le_exp (a * h), mul_nonneg ha.le hnonneg]
  have poly : 4 + B / E ≤ (4 + A) * (1 + h) ^ k := by
    have hp : 1 ≤ (1 + h) ^ k := one_le_pow₀ (by linarith)
    linarith
  have rank := determinant_forces_rank_fraction E B ((2 : ℝ) ^ E) r
    one hB (by positivity) hdet
  have strict := growth h E B r ((le_max_right _ _).trans hh) hE hB poly rank
  rw [← mul_div_assoc] at saving
  have upper := (div_le_iff₀ logpos).mp saving
  linarith only [strict, upper]

end Q484.Appendix25
