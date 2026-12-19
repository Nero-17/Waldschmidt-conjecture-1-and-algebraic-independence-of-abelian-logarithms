import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperTolerance

namespace Q484.Unnumbered20
open Q484.Scales Filter

/-- Appendix B, with the actual denominator scale rather than its polynomial lower bound. -/
theorem scaled_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      ((3 / Real.log 2) * (2 : ℝ)^(-(U^350)) +
        ((D i : ℝ)^(a/2))⁻¹) * U^101 ≤ 1 := by
  filter_upwards [h.upper_envelope hk ha 0] with i env
  have hu : (8 : ℝ) ≤ (auxU k (m i) : ℝ) := env.1
  have hn : 8 ≤ auxU k (m i) := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ (auxU k (m i) : ℝ) := (by norm_num : (1 : ℝ) ≤ 8).trans hu
  exact (upper_tolerance hn env.2.2.1
    (pow_le_pow_right₀ h1 (show (101 : ℕ) ≤ 102 by decide))).2.2

#print axioms scaled_budget
end Q484.Unnumbered20
