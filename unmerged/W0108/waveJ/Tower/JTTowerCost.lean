import JQTowerJetBudget
namespace Q484.Mixed
theorem towerCost_le_pow70 {e B H T A Y R : ℝ}
    (hR : 8 ≤ R) (hY : 0 ≤ Y)
    (he : e ≤ B + H + T + A)
    (hB : B ≤ Y * R ^ 69) (hH : H ≤ Y * R ^ 69)
    (hT : T ≤ Y * R ^ 69) (hA : A ≤ Y * R ^ 69) :
    e ≤ Y * R ^ 70 := by
  have hR0 : 0 ≤ R := by linarith
  calc
    e ≤ B + H + T + A := he
    _ ≤ Y * R ^ 69 * 4 := by linarith only [hB, hH, hT, hA]
    _ ≤ Y * R ^ 69 * R :=
      mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ R) (by positivity)
    _ = Y * R ^ 70 := by rw [mul_assoc, ← pow_succ]

theorem towerNorm_le_pow70 {E : Type*} [Norm E] {x : E}
    {e B H T A Y R : ℝ}
    (hR : 8 ≤ R) (hY : 0 ≤ Y)
    (he : e ≤ B + H + T + A)
    (hB : B ≤ Y * R ^ 69) (hH : H ≤ Y * R ^ 69)
    (hT : T ≤ Y * R ^ 69) (hA : A ≤ Y * R ^ 69)
    (hx : ‖x‖ ≤ (2 : ℝ) ^ e) :
    ‖x‖ ≤ (2 : ℝ) ^ (Y * R ^ 70) := by
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (towerCost_le_pow70 hR hY he hB hH hT hA))
end Q484.Mixed
