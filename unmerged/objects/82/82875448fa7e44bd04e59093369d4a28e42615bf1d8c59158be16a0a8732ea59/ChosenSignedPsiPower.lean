import Mathlib
namespace Q484.Signed.Direct

theorem finalJetPsi_power {x y H R T : ℝ} (J t : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 0 ≤ H)
    (hxr : x ≤ (2:ℝ)^R) (hyr : y ≤ (2:ℝ)^R) (hht : H ≤ (2:ℝ)^T) :
    x^J * H * y^t ≤ (2:ℝ)^((J:ℝ)*R + T + (t:ℝ)*R) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  rw [Real.rpow_add h₂, Real.rpow_add h₂, mul_comm (J:ℝ) R, mul_comm (t:ℝ) R,
    Real.rpow_mul_natCast h₂.le, Real.rpow_mul_natCast h₂.le]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx hxr J) hht hH (by positivity))
    (pow_le_pow_left₀ hy hyr t) (by positivity) (by positivity)

theorem finalJetPsi_extra_power {x y z R : ℝ} (n deg J : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxr : x ≤ (2:ℝ)^R) (hyr : y ≤ (2:ℝ)^R) (hzr : z ≤ (2:ℝ)^R) :
    x^n * (2:ℝ)^deg * (1*y^J) * z^J ≤
      (2:ℝ)^((n:ℝ)*R + (deg:ℝ) + (J:ℝ)*R + (J:ℝ)*R) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  rw [one_mul, Real.rpow_add h₂]
  refine mul_le_mul (finalJetPsi_power (R:=R) (T:=(deg:ℝ)) n J hx hy (by positivity)
    hxr hyr (by rw [Real.rpow_natCast])) ?_ (by positivity) (by positivity)
  rw [mul_comm (J:ℝ) R, Real.rpow_mul_natCast h₂.le]
  exact pow_le_pow_left₀ hz hzr J

#print axioms finalJetPsi_power
#print axioms finalJetPsi_extra_power
end Q484.Signed.Direct
