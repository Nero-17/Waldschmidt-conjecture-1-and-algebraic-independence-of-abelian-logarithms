import Q484.HeightFull.ChosenMeasuredBudget

namespace Q484.CompareFull.Split
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Q484.MovingCompare Q484.Local Filter

theorem rankStopWavePrecision {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ a : ℝ} (hα : α₁ ≤ exponent d k) (ha : 1 ≤ a) :
    ∀ᶠ i in atTop, Q484.Scales.precision α₁ (seq i) (deg i) ≤
      (seq i:ℝ)*(deg i:ℝ)^(2*exponent d k)*smoothR (seq i)^(a-1) := by
  filter_upwards [scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hD hR
  have hd : 1 ≤ (deg i:ℝ) := by exact_mod_cast hD
  unfold Q484.Scales.precision
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd (mul_le_mul_of_nonneg_left hα (by norm_num : (0:ℝ) ≤ 2)))
    (Nat.cast_nonneg (seq i))) ?_
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR (sub_nonneg.mpr ha))

#print axioms rankStopWavePrecision
end Q484.CompareFull.Split
