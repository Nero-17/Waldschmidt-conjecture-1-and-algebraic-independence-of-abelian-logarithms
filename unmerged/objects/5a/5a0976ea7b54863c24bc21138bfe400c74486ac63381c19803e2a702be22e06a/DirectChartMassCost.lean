import Q484.SignedFull.DirectChartMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Readout Q484.Crystal Q484.Criterion Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000

noncomputable def chartArchCost (rows vars deg scale : ℕ) (archT archLift : ℝ) : ℝ :=
  max (deg:ℝ) (Real.logb 2 (rows:ℝ) + ((deg:ℝ)*vars +
    (max (Real.logb 2 archT) (Real.logb 2 archLift)+1) +
      Real.logb 2 (max 1 (3*(scale:ℝ)))*deg))

theorem directChartMassCost (rows vars deg scale : ℕ) (archT archLift : ℝ) :
    (deg:ℝ) ≤ chartArchCost rows vars deg scale archT archLift ∧
    (rows:ℝ)*(((deg:ℝ)+1)^vars * (archT+archLift) * (max 1 (3*(scale:ℝ)))^deg) ≤
      (2:ℝ)^chartArchCost rows vars deg scale archT archLift := by
  refine ⟨le_max_left _ _, ?_⟩
  have hb (x : ℝ) : x ≤ (2:ℝ)^Real.logb 2 x := by
    by_cases h : 0 < x
    · exact (Real.rpow_logb (by norm_num) (by norm_num) h).symm.le
    · exact (le_of_not_gt h).trans (by positivity)
  have ha : archT+archLift ≤ (2:ℝ)^(max (Real.logb 2 archT) (Real.logb 2 archLift)+1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one, mul_two]
    exact add_le_add ((hb _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)))
      ((hb _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
  have hd : (deg:ℝ)+1 ≤ (2:ℝ)^(deg:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show deg+1 ≤ 2^deg from Nat.lt_two_pow_self)
  unfold chartArchCost
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _))
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (rows:ℝ)*(((deg:ℝ)+1)^vars * (2:ℝ)^(max (Real.logb 2 archT) (Real.logb 2 archLift)+1) *
        (max 1 (3*(scale:ℝ)))^deg) := by gcongr
    _ ≤ _ := by
      gcongr
      all_goals first | exact hb _ | exact hd

#print axioms directChartMassCost
end Q484.Signed.Direct
