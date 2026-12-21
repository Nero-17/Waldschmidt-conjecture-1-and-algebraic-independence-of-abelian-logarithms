import Q484.Scales.Paper
namespace Q484.Signed.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem chosenTowerRecvPrice {p m D E J b : ℕ} {R H G Cr : ℝ}
    (hR : 2 ≤ R) (hD : (D : ℝ) ≤ m*R^(b+7)) (hJ : (J : ℝ) ≤ m*R^(b+41))
    (hH : H ≤ m*R^(b+8)) (hE : (E : ℝ) ≤ R) (hG : G ≤ R^128)
    (hCr : 0 ≤ Cr) (hC : Cr ≤ R^128) (hp : Real.log p ≤ R^128) :
    Real.exp (H + D * Cr + J * (G + E * Cr + Real.log p)) ≤
      (2 : ℝ)^((m : ℝ)*R^(b+200)) := by
  have hr : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hg : G + E * Cr + Real.log p ≤ 3*R^129 := by
    have he := mul_le_mul hE hC hCr h0.le
    have h := pow_le_pow_right₀ hr (by decide : 128 ≤ (129 : ℕ))
    rw [pow_succ R 128] at h ⊢
    linarith
  have hd := mul_le_mul hD hC hCr (by positivity)
  have hj := (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) J)).trans
    (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [mul_assoc, ← pow_add] at hd
  rw [show (m : ℝ)*R^(b+41)*(3*R^129) = 3*((m : ℝ)*R^(b+170)) by
    rw [show b+170 = b+41+129 by omega,pow_add R (b+41)]; ring] at hj
  have he (s : ℕ) (hs : s ≤ b+170) := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr hs) (Nat.cast_nonneg (α := ℝ) m)
  have hbig : 10*((m : ℝ)*R^(b+170)) ≤ (m : ℝ)*R^(b+200) := by
    have ht : (10 : ℝ) ≤ R^30 := by
      exact le_trans (by norm_num : (10 : ℝ) ≤ 2^30) (pow_le_pow_left₀ (by norm_num) hR _)
    rw [show b+200 = b+170+30 by omega,pow_add R (b+170),← mul_assoc (m:ℝ) _ (R^30),mul_comm 10]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hl := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9] : (1 : ℝ)/2 ≤ Real.log 2)
    (show 0 ≤ (m : ℝ)*R^(b+200) by positivity)
  linarith only [hH,hd,hj,he (b+8) (by omega),he (b+7+128) (by omega),hbig,hl]

#print axioms chosenTowerRecvPrice
end Q484.Signed.Direct
