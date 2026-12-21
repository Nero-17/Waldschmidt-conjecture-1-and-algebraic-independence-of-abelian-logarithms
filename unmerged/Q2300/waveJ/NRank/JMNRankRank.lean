import ArithmeticFromTiers

namespace Q484.TraceNext

theorem finiteTier_weighted_log_radius {R P w B C : ℝ}
    (hR : 1 < R) (hP : 0 < P) (hw : R ^ (-C) ≤ w) :
    0 < P * (R ^ (B + 2) - R ^ B) ∧
    P * (R ^ (B + 2) - R ^ B) ≤
      w * (P * R ^ (B + C + 2)) + (1 - w) * (-(P * R ^ B)) := by
  have hr : 0 < R := by linarith
  have hw0 := (Real.rpow_pos_of_pos hr (-C)).le.trans hw
  constructor
  · exact mul_pos hP (sub_pos.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hR (by linarith : B < B + 2)))
  have h := mul_le_mul_of_nonneg_right hw
    (mul_pos hP (Real.rpow_pos_of_pos hr (B + C + 2))).le
  have he : R ^ (-C) * (P * R ^ (B + C + 2)) = P * R ^ (B + 2) := by
    rw [mul_left_comm, ← Real.rpow_add hr, show -C + (B + C + 2) = B + 2 by ring]
  rw [he] at h
  linarith only [h, mul_nonneg hw0 (mul_pos hP (Real.rpow_pos_of_pos hr B)).le]

end Q484.TraceNext
