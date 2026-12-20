import Q484.SignedFull.DirectTrimCost
namespace Q484.Signed.Direct
open Q484.HeightGrid
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

theorem psiRowFactor (n c : ℕ) (R W : ℝ) (hr : 2 ≤ R) (hw : R^200 ≤ W)
    (hn : (n:ℝ) ≤ R^64) (hc : c ≤ n) :
    Real.log ((n.factorial:ℝ)^c)/Real.log 2 ≤ W ∧ (2*(c:ℝ)+3)*((n:ℝ)+1) ≤ W := by
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 ≤ R := zero_le_one.trans h1
  have hc' : (c:ℝ) ≤ R^64 := (Nat.cast_le.mpr hc).trans hn
  constructor
  · have h := chosen_factorial_cost hr hn hc'
    have hf : 0 < n.factorial := n.factorial_pos
    have hlog := Real.log_le_log (by positivity) h
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hlog
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    exact hlog.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h1 (by decide : 192 ≤ 200)).trans hw)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  · have h64 : 1 ≤ R^64 := one_le_pow₀ h1
    have h4 : 10 ≤ R^4 := (by norm_num : (10:ℝ) ≤ 2^4).trans
      (pow_le_pow_left₀ (by norm_num) hr 4)
    calc
      _ ≤ (5*R^64)*(2*R^64) := mul_le_mul (by linarith only [hc',h64])
        (by linarith only [hn,h64]) (by positivity) (by positivity)
      _ = 10*R^128 := by ring
      _ ≤ R^4*R^128 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ W := by rw [← pow_add]; exact (pow_le_pow_right₀ h1 (by decide : 4+128 ≤ 200)).trans hw

#print axioms psiRowFactor
end Q484.Signed.Direct
