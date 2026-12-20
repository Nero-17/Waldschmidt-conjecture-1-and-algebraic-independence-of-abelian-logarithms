import Q484.SignedFull.CommonTileShape
namespace Q484.Signed
open Real
set_option maxHeartbeats 1200000

theorem tileLogLoss {t : ℝ} (ht : 0 < t) :
    logb 2 (t+1) ≤ logb 2 t + 2/t := by
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h := log_le_sub_one_of_pos (show 0 < (t+1)/t by positivity)
  rw [log_div (by positivity) ht.ne'] at h
  have he : (t+1)/t - 1 = 1/t := by field_simp; ring
  rw [he] at h
  unfold logb
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div]
  apply (div_le_iff₀ (by linarith : 0 < log 2)).2
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem commonTileVolume {C R V t H : ℕ} (hc : 0 < C) (hr : 0 < R)
    (hv : 0 < V) (ht : 0 < t) (hh : 0 < H)
    (hb : t^2*(C*R) ≤ (t+1)^2*V) :
    logb 2 ((C:ℝ)*R*H) ≤ logb 2 ((V:ℝ)*H) + 4/(t:ℝ) := by
  have h : (t:ℝ)^2*((C:ℝ)*R*H) ≤ ((t:ℝ)+1)^2*((V:ℝ)*H) := by
    rw [← mul_assoc, ← mul_assoc (((t:ℝ)+1)^2)]
    exact_mod_cast Nat.mul_le_mul_right H hb
  have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [logb_mul (by positivity) (by positivity), logb_mul (show ((t:ℝ)+1)^2 ≠ 0 by positivity) (by positivity),
      logb_pow, logb_pow] at hlog
  push_cast at hlog
  have hs := tileLogLoss (show 0 < (t:ℝ) by positivity)
  rw [show 4/(t:ℝ) = 2*(2/(t:ℝ)) by ring]
  linarith only [hs,hlog]
end Q484.Signed

