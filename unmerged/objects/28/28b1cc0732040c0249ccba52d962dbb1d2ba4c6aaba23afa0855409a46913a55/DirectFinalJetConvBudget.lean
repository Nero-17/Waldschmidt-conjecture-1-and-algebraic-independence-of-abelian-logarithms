import Mathlib
namespace Q484.CrystalFull

theorem jetConvBudget {P Ptarget surcharge fee : ℝ}
    (hf : fee ≤ (2:ℝ)^(40*surcharge)) (hp : Ptarget + surcharge ≤ P) :
    (2:ℝ)^(-40*P)*fee ≤ (2:ℝ)^(-40*Ptarget) := by
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (2:ℝ)^(-40*P))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem jetConvBudget_log {P Ptarget fee : ℝ}
    (hp : Ptarget + Real.logb 2 (max 1 fee)/40 ≤ P) :
    (2:ℝ)^(-40*P)*fee ≤ (2:ℝ)^(-40*Ptarget) := by
  refine jetConvBudget ?_ hp
  rw [show 40*(Real.logb 2 (max 1 fee)/40) = Real.logb 2 (max 1 fee) by ring,
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity)]
  exact le_max_right _ _

#print axioms jetConvBudget
#print axioms jetConvBudget_log
end Q484.CrystalFull
