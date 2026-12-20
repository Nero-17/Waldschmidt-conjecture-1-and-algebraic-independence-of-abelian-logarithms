import Q484.Scales.PaperDefs

namespace Q484.Mixed
open Q484.Scales
set_option maxHeartbeats 1200000

theorem trueReceiveScale {bits d J p m w : ℕ} {R H δ : ℝ}
    (hR : 5 ≤ R) (hδ : 0 < δ)
    (hb : (bits:ℝ) ≤ m * R^w) (hd : (d:ℝ) ≤ m * R^w) (hj : (J:ℝ) ≤ m * R^w)
    (hh : H ≤ (2:ℝ)^(R^w)) (hi : δ⁻¹ ≤ (2:ℝ)^(R^w)) (hp : (p:ℝ) ≤ (2:ℝ)^(R^w)) :
    (2:ℝ)^bits * (max 1 H)^d / δ^J * (p:ℝ)^(2*J) ≤ (2:ℝ)^((m:ℝ)*R^(w+w+1)) := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hW : 1 ≤ R^w := one_le_pow₀ hR1
  have hW0 : 0 ≤ R^w := by positivity
  have hbase : 1 ≤ (2:ℝ)^(R^w) := Real.one_le_rpow (by norm_num) hW0
  have hH := max_le hbase hh
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (2:ℝ)^bits * ((2:ℝ)^(R^w))^d * ((2:ℝ)^(R^w))^J * ((2:ℝ)^(R^w))^(2*J) := by
      gcongr
    _ = (2:ℝ)^((bits:ℝ) + R^w*d + R^w*J + R^w*(2*J)) := by
      rw [show (2:ℝ) * J = ((2*J:ℕ) : ℝ) by norm_cast]
      simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_mul_natCast,
        Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h₁ := mul_le_mul_of_nonneg_left hd hW0
      have h₂ := mul_le_mul_of_nonneg_left hj hW0
      have h₃ := mul_le_mul_of_nonneg_left hW (show 0 ≤ (m:ℝ)*R^w by positivity)
      have h₄ := mul_le_mul_of_nonneg_left hR (show 0 ≤ (m:ℝ)*R^w*R^w by positivity)
      rw [pow_succ,pow_add]
      linarith

#print axioms trueReceiveScale
end Q484.Mixed
