import Q484.Scales.Absorption
import Q484.MovingCompare.Spaces
import Q484.Local.BallPlaces

namespace Q484.JointCrystal
open Q484.Scales Q484.MovingCompare Q484.Local Filter

/-- The same index cutoff works for all receiving fields with the stated
degree and root discriminant bound. -/
theorem manyPairAtlasThreshold {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {a : ℝ} (ha₀ : 0 < a) (e₁ : ℕ) :
    ∀ᶠ i in atTop, ∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (seq i:ℝ)^e₁ →
      ballThreshold K ≤ (seq i:ℝ)*(deg i:ℝ)^(2*a) := by
  have ha : 0 < 2*a := by positivity
  filter_upwards [scale.threshold ha (2*(e₁:ℝ)),
    scale.m_top.eventually (eventually_gt_atTop 0)] with i he hm
  intro K _ _ hfield
  have hm' : 0 < (seq i:ℝ) := Nat.cast_pos.mpr hm
  have h₁ := (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg K)).trans hfield
  have h₂ := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K))).trans hfield
  have hprod := mul_le_mul h₁ h₂ (Q484.Division.rootDiscr_nonneg K) (by positivity)
  have hpos : 0 < (Module.finrank ℚ K:ℝ) * Q484.Division.rootDiscr K := by
    have hdeg : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
    have hdisc : 0 < |(NumberField.discr K:ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    exact mul_pos hdeg (Real.rpow_pos_of_pos hdisc _)
  unfold ballThreshold
  refine (Real.log_le_log hpos hprod).trans ?_
  rw [Real.log_mul (pow_pos hm' _).ne' (pow_pos hm' _).ne', Real.log_pow]
  calc
    _ = (2*(e₁:ℝ))*Real.log (seq i:ℝ) := by ring
    _ ≤ (2*(e₁:ℝ))*(seq i:ℝ) := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hm']) (by positivity)
    _ ≤ _ := by rw [mul_comm (2*(e₁:ℝ))]; exact mul_le_mul_of_nonneg_left he hm'.le

#print axioms manyPairAtlasThreshold
end Q484.JointCrystal


