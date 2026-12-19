import Q484.JointCrystal.ManyPairAtlasCost
namespace Q484.JointCrystal
set_option maxHeartbeats 1400000

theorem manyPairAtlasBudget {T card b p : ℕ} {P R M c r : ℝ}
    (hcard : 0 < card) (hb : 0 < b) (hp : 1 ≤ P) (hr : 16 ≤ R)
    (hc : Real.log b ≤ R) (h : ((card * T.factorial : ℕ) : ℝ) ≤ (2:ℝ)^P)
    (hprime : 1 < p) (hm : 0 ≤ M) (he : 0 ≤ c) (hexp : c+136 ≤ r)
    (hM : M ≤ P*R^(c+135)) (hlog : Real.log p ≤ P*R^(c+135)) :
    P*R^(c+135) + 2*(⌈M / (Real.log p / Real.log 2)⌉₊:ℝ)*Real.log p +
      Real.log ((card*b^T*T.factorial : ℕ):ℝ) ≤ P*R^r * Real.log 2 := by
  have hr1 : 1 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hP : 0 < P := by linarith
  have ht := manyPairAtlasRightCost hcard hb hp hr1 hc h
  have hl := manyPairAtlasLiftCost hprime hm
  have hpr : P*R ≤ P*R^(c+135) := by
    have hle := Real.rpow_le_rpow_of_exponent_le hr1 (show (1:ℝ) ≤ c+135 by linarith)
    rw [Real.rpow_one] at hle
    exact mul_le_mul_of_nonneg_left hle hP.le
  have hcost : P*R^(c+135)*R ≤ P*R^r := by
    rw [mul_assoc,← Real.rpow_add_one hR.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hP.le
  have h16 := mul_le_mul_of_nonneg_left hr (show 0 ≤ P*R^(c+135) by positivity)
  have half := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0 ≤ P*R^r by positivity)
  linarith only [ht,hl,hM,hlog,hpr,hcost,h16,half]

#print axioms manyPairAtlasBudget
end Q484.JointCrystal
