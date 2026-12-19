import Q484.ReceivingFull.GridScale
namespace Q484.QuantTheta
open Q484.ReceivingFull Q484.Scales Q484.Division Q484.Local Filter

theorem layerBallThreshold (ef : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F],
    (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ (m:ℝ)^ef → ballThreshold F ≤ m := by
  filter_upwards [gridScale 0 0 0 0 0 ef 1] with m h
  intro F _ _ hb
  letI : NeZero (m^0) := ⟨by simp⟩
  exact (h F (by simpa only [one_mul] using hb)).2.2.2.2.2.2

theorem layerBallCost {m D : ℕ → ℕ} (h : PaperScale m D) (ef : ℕ) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F],
    (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ (m j:ℝ)^ef →
    ∀ w : ℝ, 0 ≤ w → ballThreshold F ≤ (m j:ℝ) * smoothR (m j)^w := by
  filter_upwards [h.m_top.eventually (layerBallThreshold ef),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j bound hR
  intro F _ _ hF w hw
  exact (bound F hF).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hR hw))

#print axioms layerBallThreshold
#print axioms layerBallCost
end Q484.QuantTheta
