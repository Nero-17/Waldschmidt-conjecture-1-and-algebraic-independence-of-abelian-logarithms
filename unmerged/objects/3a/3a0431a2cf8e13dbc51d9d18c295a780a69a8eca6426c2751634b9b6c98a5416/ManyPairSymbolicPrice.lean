import Q484.SingleCrystal.StreamWideLimit
import Q484.Scales.CoordinateInitial
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2200000

theorem manyPairSymbolicPrice {J t : ℕ} {R T L A C : ℝ}
    (hr : 5 ≤ R) (ht : 1 ≤ T) (hj : (J:ℝ) ≤ T) (hs : (t:ℝ) ≤ T*R)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hl' : L ≤ (2:ℝ)^R) (ha' : A ≤ (2:ℝ)^R) (hc' : C ≤ (2:ℝ)^R) :
    L * (A^J * (C^J * Real.exp T * (max (Real.exp (R^132)) 1)^t)) ≤
      (2:ℝ)^(T*R^135) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_le_one.trans hr1
  have ht0 := zero_le_one.trans ht
  have he (x : ℝ) (hx : 0 ≤ x) : Real.exp x ≤ (2:ℝ)^(x*R) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hb : 1 ≤ Real.log 2 * R := by nlinarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hb hx]
  have hx : max (Real.exp (R^132)) 1 ≤ (2:ℝ)^(R^132*R) :=
    max_le (he _ (by positivity)) (Real.one_le_rpow (by norm_num) (by positivity))
  calc
    _ ≤ (2:ℝ)^R * (((2:ℝ)^R)^J * (((2:ℝ)^R)^J * (2:ℝ)^(T*R) *
        ((2:ℝ)^(R^132*R))^t)) := by
      have h := he T ht0
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hm : T*R ≤ T*R^134 := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 134)) ht0
      have h₁ : R ≤ T*R := le_mul_of_one_le_left hr0 ht
      have h₂ := mul_le_mul_of_nonneg_left hj hr0
      have h₃ := mul_le_mul_of_nonneg_left hs (show 0 ≤ R^132*R by positivity)
      have h₄ := mul_le_mul_of_nonneg_left hr (show 0 ≤ T*R^134 by positivity)
      linarith only [hm,h₁,h₂,h₃,h₄]

#print axioms manyPairSymbolicPrice
end Q484.JointCrystal
