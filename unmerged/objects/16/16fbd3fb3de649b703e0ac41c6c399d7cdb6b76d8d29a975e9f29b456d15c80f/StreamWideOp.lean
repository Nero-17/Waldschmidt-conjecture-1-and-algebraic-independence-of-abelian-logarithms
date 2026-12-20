import Q484.Scales.CoordinateInitial
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2200000

theorem streamWideOp {k p dim size degree U t : ℕ} {B R mass₀ : ℝ}
    (hr : 4 ≤ R) (hk : (k:ℝ) ≤ R) (hp : (p:ℝ) ≤ R) (hu : (U:ℝ) ≤ R)
    (hb : 1 ≤ B) (ht : B*R^4 ≤ (t:ℝ))
    (hd : dim ≤ 2^U) (hs : size ≤ 2^U)
    (hm : mass₀ ≤ (2:ℝ)^B) (he : (degree:ℝ) ≤ B) :
    (1+(dim:ℝ)*(max 1 mass₀)^k)^p * (max 1 (size:ℝ))^(p*(k*degree)) ≤ 2^t := by
  have hR : 1 ≤ R := by linarith
  have hB : 0 ≤ B := by linarith
  have hx : (dim:ℝ) ≤ (2:ℝ)^(U:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hd
  have hy : max 1 (size:ℝ) ≤ (2:ℝ)^(U:ℝ) := by
    rw [Real.rpow_natCast]
    exact max_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hs)
  have hm' : max 1 mass₀ ≤ (2:ℝ)^B := max_le (Real.one_le_rpow (by norm_num) hB) hm
  have ha : 1+(dim:ℝ)*(max 1 mass₀)^k ≤ (2:ℝ)^((U:ℝ)+B*k+1) := by
    rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    have h₁ : 1 ≤ (2:ℝ)^((U:ℝ)+B*k) := Real.one_le_rpow (by norm_num) (by positivity)
    have h₂ : (dim:ℝ)*(max 1 mass₀)^k ≤ (2:ℝ)^((U:ℝ)+B*k) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      gcongr
    linarith
  calc
    _ ≤ ((2:ℝ)^((U:ℝ)+B*k+1))^p * ((2:ℝ)^(U:ℝ))^(p*(k*degree)) := by gcongr
    _ ≤ (2:ℝ)^t := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      calc
        _ ≤ (R*B+B*R+R*B)*R + R*(R*(R*B)) := by
          have h₁ := hu.trans (le_mul_of_one_le_right (by linarith : 0 ≤ R) hb)
          have h₂ := one_le_mul_of_one_le_of_one_le hR hb
          exact add_le_add (mul_le_mul (add_le_add (add_le_add h₁ (by gcongr)) h₂)
            hp (by positivity) (by positivity)) (by gcongr)
        _ ≤ B*R^4 := by
          have h₁ : R^2 ≤ R^3 := pow_le_pow_right₀ hR (by decide)
          linarith only [mul_le_mul_of_nonneg_left h₁ hB,
            mul_le_mul_of_nonneg_left hr (show 0 ≤ B*R^3 by positivity)]
        _ ≤ _ := ht
#print axioms streamWideOp
end Q484.SingleCrystal
